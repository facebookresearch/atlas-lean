/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Minor
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-!
# `K₅` and `K₃,₃` minors from a necklace

A *necklace* in a simple graph `G` is a cyclic family `P 0, …, P (D-1)` of pairwise disjoint,
internally connected sets of vertices such that `P r` is adjacent to `P (r + 1)` (indices modulo
`D`). Let `x` and `y` be adjacent vertices outside the necklace, and `w r ∈ P r` for each `r`.

* If three distinct beads have their `w` adjacent to both `x` and `y`, then `G` has a `K₅`
  minor: `{x}`, `{y}` and the three arcs of the necklace between those beads
  (`hasK5Minor_of_necklace`).
* If `x` is adjacent to `w i` and `w k`, and `y` to `w j` and `w l`, with `i < j < k < l`,
  then `G` has a `K₃,₃` minor: `{x}` and the two arcs strictly between `P i` and `P k` on one
  side, `{y}`, `P i` and `P k` on the other (`hasK33Minor_of_necklace`).

These are the two obstructions in Thomassen's proof of Kuratowski's theorem (C. Thomassen,
*Kuratowski's theorem*, J. Graph Theory 5 (1981) 225-241).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- **Internally connected set.** A set $S$ of vertices of $G$ is internally connected if any
two vertices of $S$ are joined by a walk of $G$ all of whose vertices lie in $S$. -/
def InternallyConnected (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ S

/-- The union $S \cup T$ of two internally connected sets joined by an edge is internally
connected. -/
theorem InternallyConnected.union {S T : Set V} (hS : InternallyConnected G S)
    (hT : InternallyConnected G T) (h : ∃ a ∈ S, ∃ b ∈ T, G.Adj a b) :
    InternallyConnected G (S ∪ T) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  have cross : ∀ u ∈ S, ∀ v ∈ T, ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ S ∪ T := by
    intro u hu v hv
    obtain ⟨p, hp⟩ := hS u hu a ha
    obtain ⟨q, hq⟩ := hT b hb v hv
    refine ⟨p.append (.cons hab q), fun w hw => ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
    rcases hw with hw | rfl | hw
    · exact Or.inl (hp w hw)
    · exact Or.inl ha
    · exact Or.inr (hq w hw)
  rintro u (hu | hu) v (hv | hv)
  · obtain ⟨p, hp⟩ := hS u hu v hv
    exact ⟨p, fun w hw => Or.inl (hp w hw)⟩
  · exact cross u hu v hv
  · obtain ⟨p, hp⟩ := cross v hv u hu
    exact ⟨p.reverse, fun w hw => hp w (by simpa using hw)⟩
  · obtain ⟨p, hp⟩ := hT u hu v hv
    exact ⟨p, fun w hw => Or.inr (hp w hw)⟩

/-- The arc of a necklace from bead `a` to bead `b - 1`, indices taken modulo `D`. -/
def necklaceArc (P : ℕ → Set V) (D a b : ℕ) : Set V :=
  {v | ∃ r, a ≤ r ∧ r < b ∧ v ∈ P (r % D)}

/-- If $a \le r < b$ and $v \in P(r \bmod D)$, then $v$ lies in the arc from $a$ to $b$. -/
theorem mem_necklaceArc {P : ℕ → Set V} {D a b r : ℕ} (har : a ≤ r) (hrb : r < b) {v : V}
    (hv : v ∈ P (r % D)) : v ∈ necklaceArc P D a b :=
  ⟨r, har, hrb, hv⟩

/-- Arcs of a necklace are internally connected. -/
theorem necklaceArc_connected {P : ℕ → Set V} {D : ℕ} (hD : 0 < D)
    (hconn : ∀ r < D, InternallyConnected G (P r))
    (hadj : ∀ r < D, ∃ a ∈ P r, ∃ b ∈ P ((r + 1) % D), G.Adj a b) {a b : ℕ} (hab : a < b) :
    InternallyConnected G (necklaceArc P D a b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    intro u ⟨r, hr1, hr2, hu⟩ v ⟨r', hr1', hr2', hv⟩
    have hrr : r' = r := by omega
    rw [hrr] at hv
    obtain ⟨p, hp⟩ := hconn _ (Nat.mod_lt _ hD) u hu v hv
    exact ⟨p, fun w hw => ⟨r, hr1, hr2, hp w hw⟩⟩
  | succ b hab ih =>
    have heq : necklaceArc P D a (b + 1) = necklaceArc P D a b ∪ P (b % D) := by
      ext v
      constructor
      · rintro ⟨r, hr1, hr2, hv⟩
        rcases Nat.lt_or_ge r b with h | h
        · exact Or.inl ⟨r, hr1, h, hv⟩
        · obtain rfl : r = b := by omega
          exact Or.inr hv
      · rintro (⟨r, hr1, hr2, hv⟩ | hv)
        · exact ⟨r, hr1, by omega, hv⟩
        · exact ⟨b, by omega, by omega, hv⟩
    rw [heq]
    refine ih.union (hconn _ (Nat.mod_lt _ hD)) ?_
    obtain ⟨u, hu, v, hv, huv⟩ := hadj ((b - 1) % D) (Nat.mod_lt _ hD)
    refine ⟨u, ⟨b - 1, by omega, by omega, hu⟩, v, ?_, huv⟩
    have : ((b - 1) % D + 1) % D = b % D := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega)]
    rwa [this] at hv

/-- Arcs over residues that never coincide are disjoint. -/
theorem disjoint_necklaceArc {P : ℕ → Set V} {D : ℕ} (hD : 0 < D)
    (hdisj : ∀ r < D, ∀ r' < D, r ≠ r' → Disjoint (P r) (P r')) {a b c d : ℕ}
    (h : ∀ r r', a ≤ r → r < b → c ≤ r' → r' < d → r % D ≠ r' % D) :
    Disjoint (necklaceArc P D a b) (necklaceArc P D c d) := by
  rw [Set.disjoint_left]
  rintro v ⟨r, hr1, hr2, hv⟩ ⟨r', hr1', hr2', hv'⟩
  exact Set.disjoint_left.mp (hdisj _ (Nat.mod_lt _ hD) _ (Nat.mod_lt _ hD)
    (h r r' hr1 hr2 hr1' hr2')) hv hv'

/-- For $r < 2D$: either $r < D$ and $r \bmod D = r$, or $D \le r$ and $r \bmod D = r - D$. -/
theorem mod_eq_of_lt_two_mul {r D : ℕ} (h : r < 2 * D) :
    (r < D ∧ r % D = r) ∨ (D ≤ r ∧ r % D = r - D) := by
  rcases Nat.lt_or_ge r D with h' | h'
  · exact Or.inl ⟨h', Nat.mod_eq_of_lt h'⟩
  · refine Or.inr ⟨h', ?_⟩
    rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]

/-- An arc avoids every vertex that no bead contains. -/
theorem notMem_necklaceArc {P : ℕ → Set V} {D : ℕ} (hD : 0 < D) {x : V} (hx : ∀ r < D, x ∉ P r)
    {a b : ℕ} : x ∉ necklaceArc P D a b := fun ⟨_, _, _, h⟩ => hx _ (Nat.mod_lt _ hD) h

/-- Consecutive beads around the end of a necklace: bead `(i + D - 1) mod D` is adjacent to bead
`i`. -/
theorem adj_prev_bead {P : ℕ → Set V} {D : ℕ} (hD : 0 < D)
    (hadj : ∀ r < D, ∃ a ∈ P r, ∃ b ∈ P ((r + 1) % D), G.Adj a b) {i : ℕ} (hi : i < D) :
    ∃ a ∈ P ((i + D - 1) % D), ∃ b ∈ P i, G.Adj a b := by
  obtain ⟨u, hu, v, hv, huv⟩ := hadj ((i + D - 1) % D) (Nat.mod_lt _ hD)
  refine ⟨u, hu, v, ?_, huv⟩
  have : ((i + D - 1) % D + 1) % D = i := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rwa [this] at hv

/-- **A `K₅` minor from a necklace.** Let $P_0, \dots, P_{D-1}$ be a necklace in $G$ avoiding the
adjacent vertices $x, y$, with $w_r \in P_r$. If $w_i, w_j, w_k$ for some $i < j < k < D$ are all
adjacent to both $x$ and $y$, then $G$ has a $K_5$ minor. -/
theorem hasK5Minor_of_necklace {x y : V} (hxy : G.Adj x y) {D : ℕ} {P : ℕ → Set V}
    {w : ℕ → V} (hw : ∀ r < D, w r ∈ P r) (hxP : ∀ r < D, x ∉ P r) (hyP : ∀ r < D, y ∉ P r)
    (hdisj : ∀ r < D, ∀ r' < D, r ≠ r' → Disjoint (P r) (P r'))
    (hconn : ∀ r < D, InternallyConnected G (P r))
    (hadj : ∀ r < D, ∃ a ∈ P r, ∃ b ∈ P ((r + 1) % D), G.Adj a b)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hkD : k < D)
    (hx : ∀ r, r = i ∨ r = j ∨ r = k → G.Adj x (w r))
    (hy : ∀ r, r = i ∨ r = j ∨ r = k → G.Adj y (w r)) : HasK5Minor G := by
  have hD : 0 < D := by omega
  have hwarc : ∀ {a b r}, a ≤ r → r < b → r < D → w r ∈ necklaceArc P D a b := fun h1 h2 h3 =>
    mem_necklaceArc h1 h2 (by rw [Nat.mod_eq_of_lt h3]; exact hw _ h3)
  let S : Fin 5 → Set V :=
    ![{x}, {y}, necklaceArc P D i j, necklaceArc P D j k, necklaceArc P D k (i + D)]
  have hres : ∀ {r}, r < 2 * D → (r < D ∧ r % D = r) ∨ (D ≤ r ∧ r % D = r - D) :=
    mod_eq_of_lt_two_mul
  have hdis : ∀ a b : Fin 5, a < b → Disjoint (S a) (S b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> (try (exfalso; revert hab; decide)) <;> dsimp [S] <;>
      first
      | exact Set.disjoint_singleton.mpr (G.ne_of_adj hxy)
      | exact Set.disjoint_singleton_left.mpr (notMem_necklaceArc hD hxP)
      | exact Set.disjoint_singleton_left.mpr (notMem_necklaceArc hD hyP)
      | refine disjoint_necklaceArc hD hdisj fun r r' h1 h2 h3 h4 => ?_
        rcases hres (show r < 2 * D by omega) with ⟨_, e⟩ | ⟨_, e⟩ <;>
          rcases hres (show r' < 2 * D by omega) with ⟨_, e'⟩ | ⟨_, e'⟩ <;> rw [e, e'] <;> omega
  have hadjS : ∀ a b : Fin 5, a < b → ∃ u ∈ S a, ∃ v ∈ S b, G.Adj u v := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> (try (exfalso; revert hab; decide)) <;> dsimp [S]
    · exact ⟨x, rfl, y, rfl, hxy⟩
    · exact ⟨x, rfl, w i, hwarc le_rfl hij (by omega), hx i (Or.inl rfl)⟩
    · exact ⟨x, rfl, w j, hwarc le_rfl hjk (by omega), hx j (Or.inr (Or.inl rfl))⟩
    · exact ⟨x, rfl, w k, hwarc le_rfl (by omega) hkD, hx k (Or.inr (Or.inr rfl))⟩
    · exact ⟨y, rfl, w i, hwarc le_rfl hij (by omega), hy i (Or.inl rfl)⟩
    · exact ⟨y, rfl, w j, hwarc le_rfl hjk (by omega), hy j (Or.inr (Or.inl rfl))⟩
    · exact ⟨y, rfl, w k, hwarc le_rfl (by omega) hkD, hy k (Or.inr (Or.inr rfl))⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj (j - 1) (by omega)
      refine ⟨u, mem_necklaceArc (r := j - 1) (by omega) (by omega) ?_, v,
        mem_necklaceArc (r := j) le_rfl hjk ?_, huv⟩
      · rwa [Nat.mod_eq_of_lt (by omega)]
      · rwa [Nat.sub_add_cancel (by omega)] at hv
    · obtain ⟨u, hu, v, hv, huv⟩ := adj_prev_bead hD hadj (show i < D by omega)
      exact ⟨v, mem_necklaceArc (r := i) le_rfl hij (by rwa [Nat.mod_eq_of_lt (by omega)]), u,
        mem_necklaceArc (r := i + D - 1) (by omega) (by omega) hu, huv.symm⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj (k - 1) (by omega)
      refine ⟨u, mem_necklaceArc (r := k - 1) (by omega) (by omega) ?_, v,
        mem_necklaceArc (r := k) le_rfl (by omega) ?_, huv⟩
      · rwa [Nat.mod_eq_of_lt (by omega)]
      · rwa [Nat.sub_add_cancel (by omega)] at hv
  refine ⟨S, fun a => ?_, fun a b hab x hxa hxb => ?_, fun a => ?_, fun a b hab => ?_⟩
  · fin_cases a <;> dsimp [S]
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
    · exact ⟨w i, hwarc le_rfl hij (by omega)⟩
    · exact ⟨w j, hwarc le_rfl hjk (by omega)⟩
    · exact ⟨w k, hwarc le_rfl (by omega) hkD⟩
  · rcases lt_or_gt_of_ne hab with h | h
    · exact Set.disjoint_left.mp (hdis a b h) hxa hxb
    · exact Set.disjoint_left.mp (hdis b a h) hxb hxa
  · fin_cases a <;> dsimp [S]
    · rintro u rfl v rfl
      exact ⟨.nil, by simp⟩
    · rintro u rfl v rfl
      exact ⟨.nil, by simp⟩
    · exact necklaceArc_connected hD hconn hadj hij
    · exact necklaceArc_connected hD hconn hadj hjk
    · exact necklaceArc_connected hD hconn hadj (by omega)
  · rcases lt_or_gt_of_ne hab with h | h
    · exact hadjS a b h
    · obtain ⟨u, hu, v, hv, huv⟩ := hadjS b a h
      exact ⟨v, hv, u, hu, huv.symm⟩

/-- **A `K₃,₃` minor from a necklace.** Let $P_0, \dots, P_{D-1}$ be a necklace in $G$ avoiding the
adjacent vertices $x, y$, with $w_r \in P_r$. If $x$ is adjacent to $w_i$ and $w_k$, and $y$ to
$w_j$ and $w_l$, for some $i < j < k < l < D$, then $G$ has a $K_{3,3}$ minor. -/
theorem hasK33Minor_of_necklace {x y : V} (hxy : G.Adj x y) {D : ℕ} {P : ℕ → Set V}
    {w : ℕ → V} (hw : ∀ r < D, w r ∈ P r) (hxP : ∀ r < D, x ∉ P r) (hyP : ∀ r < D, y ∉ P r)
    (hdisj : ∀ r < D, ∀ r' < D, r ≠ r' → Disjoint (P r) (P r'))
    (hconn : ∀ r < D, InternallyConnected G (P r))
    (hadj : ∀ r < D, ∃ a ∈ P r, ∃ b ∈ P ((r + 1) % D), G.Adj a b)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hlD : l < D)
    (hxi : G.Adj x (w i)) (hxk : G.Adj x (w k)) (hyj : G.Adj y (w j)) (hyl : G.Adj y (w l)) :
    HasK33Minor G := by
  have hD : 0 < D := by omega
  have hwarc : ∀ {a b r}, a ≤ r → r < b → r < D → w r ∈ necklaceArc P D a b := fun h1 h2 h3 =>
    mem_necklaceArc h1 h2 (by rw [Nat.mod_eq_of_lt h3]; exact hw _ h3)
  have hres : ∀ {r}, r < 2 * D → (r < D ∧ r % D = r) ∨ (D ≤ r ∧ r % D = r - D) :=
    mod_eq_of_lt_two_mul
  let L : Fin 3 → Set V := ![{x}, necklaceArc P D (i + 1) k, necklaceArc P D (k + 1) (i + D)]
  let R : Fin 3 → Set V := ![{y}, necklaceArc P D i (i + 1), necklaceArc P D k (k + 1)]
  have harcs : ∀ {a b c d : ℕ}, b ≤ 2 * D → d ≤ 2 * D →
      (∀ r r', a ≤ r → r < b → c ≤ r' → r' < d → r < D → r' < D → r ≠ r') →
      (∀ r r', a ≤ r → r < b → c ≤ r' → r' < d → r < D → D ≤ r' → r ≠ r' - D) →
      (∀ r r', a ≤ r → r < b → c ≤ r' → r' < d → D ≤ r → r' < D → r - D ≠ r') →
      (∀ r r', a ≤ r → r < b → c ≤ r' → r' < d → D ≤ r → D ≤ r' → r ≠ r') →
      Disjoint (necklaceArc P D a b) (necklaceArc P D c d) := by
    intro a b c d hb hd h1 h2 h3 h4
    refine disjoint_necklaceArc hD hdisj fun r r' ha hrb hc hrd => ?_
    rcases hres (show r < 2 * D by omega) with ⟨hr, e⟩ | ⟨hr, e⟩ <;>
      rcases hres (show r' < 2 * D by omega) with ⟨hr', e'⟩ | ⟨hr', e'⟩ <;> rw [e, e']
    · exact h1 r r' ha hrb hc hrd hr hr'
    · exact h2 r r' ha hrb hc hrd hr hr'
    · exact h3 r r' ha hrb hc hrd hr hr'
    · have := h4 r r' ha hrb hc hrd hr hr'
      omega
  have hLR : ∀ a b, Disjoint (L a) (R b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp [L, R]
    · exact Set.disjoint_singleton.mpr (G.ne_of_adj hxy)
    · exact Set.disjoint_singleton_left.mpr (notMem_necklaceArc hD hxP)
    · exact Set.disjoint_singleton_left.mpr (notMem_necklaceArc hD hxP)
    · exact Set.disjoint_singleton_right.mpr (notMem_necklaceArc hD hyP)
    · exact harcs (by omega) (by omega) (by intros; omega) (by intros; omega) (by intros; omega)
        (by intros; omega)
    · exact harcs (by omega) (by omega) (by intros; omega) (by intros; omega) (by intros; omega)
        (by intros; omega)
    · exact Set.disjoint_singleton_right.mpr (notMem_necklaceArc hD hyP)
    · exact harcs (by omega) (by omega) (by intros; omega) (by intros; omega) (by intros; omega)
        (by intros; omega)
    · exact harcs (by omega) (by omega) (by intros; omega) (by intros; omega) (by intros; omega)
        (by intros; omega)
  have hLL : ∀ a b : Fin 3, a < b → Disjoint (L a) (L b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> (try (exfalso; revert hab; decide)) <;> dsimp [L]
    · exact Set.disjoint_singleton_left.mpr (notMem_necklaceArc hD hxP)
    · exact Set.disjoint_singleton_left.mpr (notMem_necklaceArc hD hxP)
    · exact harcs (by omega) (by omega) (by intros; omega) (by intros; omega) (by intros; omega)
        (by intros; omega)
  have hRR : ∀ a b : Fin 3, a < b → Disjoint (R a) (R b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> (try (exfalso; revert hab; decide)) <;> dsimp [R]
    · exact Set.disjoint_singleton_left.mpr (notMem_necklaceArc hD hyP)
    · exact Set.disjoint_singleton_left.mpr (notMem_necklaceArc hD hyP)
    · exact harcs (by omega) (by omega) (by intros; omega) (by intros; omega) (by intros; omega)
        (by intros; omega)
  have hsingle : ∀ v : V, InternallyConnected G {v} := by
    rintro v u rfl u' rfl
    exact ⟨.nil, by simp⟩
  refine ⟨L, R, fun a => ?_, fun b => ?_, fun a b v hva hvb => Set.disjoint_left.mp (hLR a b)
    hva hvb, fun a b hab v hva hvb => ?_, fun a b hab v hva hvb => ?_, fun a => ?_, fun b => ?_,
    fun a b => ?_⟩
  · fin_cases a <;> dsimp [L]
    · exact ⟨x, rfl⟩
    · exact ⟨w j, hwarc (by omega) hjk (by omega)⟩
    · exact ⟨w l, hwarc (by omega) (by omega) hlD⟩
  · fin_cases b <;> dsimp [R]
    · exact ⟨y, rfl⟩
    · exact ⟨w i, hwarc le_rfl (by omega) (by omega)⟩
    · exact ⟨w k, hwarc le_rfl (by omega) (by omega)⟩
  · rcases lt_or_gt_of_ne hab with h | h
    · exact Set.disjoint_left.mp (hLL a b h) hva hvb
    · exact Set.disjoint_left.mp (hLL b a h) hvb hva
  · rcases lt_or_gt_of_ne hab with h | h
    · exact Set.disjoint_left.mp (hRR a b h) hva hvb
    · exact Set.disjoint_left.mp (hRR b a h) hvb hva
  · fin_cases a <;> dsimp [L]
    · exact hsingle x
    · exact necklaceArc_connected hD hconn hadj (by omega)
    · exact necklaceArc_connected hD hconn hadj (by omega)
  · fin_cases b <;> dsimp [R]
    · exact hsingle y
    · exact necklaceArc_connected hD hconn hadj (by omega)
    · exact necklaceArc_connected hD hconn hadj (by omega)
  · fin_cases a <;> fin_cases b <;> dsimp [L, R]
    · exact ⟨x, rfl, y, rfl, hxy⟩
    · exact ⟨x, rfl, w i, hwarc le_rfl (by omega) (by omega), hxi⟩
    · exact ⟨x, rfl, w k, hwarc le_rfl (by omega) (by omega), hxk⟩
    · exact ⟨w j, hwarc (by omega) hjk (by omega), y, rfl, hyj.symm⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj i (by omega)
      rw [Nat.mod_eq_of_lt (show i + 1 < D by omega)] at hv
      exact ⟨v, mem_necklaceArc (r := i + 1) le_rfl (by omega)
          (by rwa [Nat.mod_eq_of_lt (by omega)]),
        u, mem_necklaceArc (r := i) le_rfl (by omega)
          (by rwa [Nat.mod_eq_of_lt (by omega)]), huv.symm⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj (k - 1) (by omega)
      rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hv
      exact ⟨u, mem_necklaceArc (r := k - 1) (by omega) (by omega)
        (by rwa [Nat.mod_eq_of_lt (show k - 1 < D by omega)]), v,
        mem_necklaceArc (r := k) le_rfl (by omega) hv, huv⟩
    · exact ⟨w l, hwarc (by omega) (by omega) hlD, y, rfl, hyl.symm⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := adj_prev_bead hD hadj (show i < D by omega)
      exact ⟨u, mem_necklaceArc (r := i + D - 1) (by omega) (by omega) hu, v,
        mem_necklaceArc (r := i) le_rfl (by omega) (by rwa [Nat.mod_eq_of_lt (by omega)]), huv⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj k (by omega)
      rw [Nat.mod_eq_of_lt (show k + 1 < D by omega)] at hv
      exact ⟨v, mem_necklaceArc (r := k + 1) le_rfl (by omega)
          (by rwa [Nat.mod_eq_of_lt (by omega)]),
        u, mem_necklaceArc (r := k) le_rfl (by omega)
          (by rwa [Nat.mod_eq_of_lt (by omega)]), huv.symm⟩

end MetaMathlibExt.FourColor
