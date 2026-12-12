/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Immerman.Blocks
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

/-!
# The layers of inductive counting

For a relation $G$ on the nodes $\{0, \dots, N - 1\}$ and a start node $k_0 < N$, the layer
$R_m$ (`reachLayer N G k0 m`) is the set of nodes reachable from $k_0$ by $m$ steps, each of which
either stays put or follows an edge. The layers increase and are constant from $m = N$ on, and
$R_N$ is the set of nodes reachable from $k_0$ (`mem_reachLayer_iff`). The file also describes the
iterated relations that the loops of the inductive-counting program walk through
(`iterRel_path`, `iterRel_count`, `iterRel_flag`).

The inductive counting method is due to N. Immerman, "Nondeterministic space is closed under
complementation", SIAM Journal on Computing 17 (1988), 935-938, and R. Szelepcsényi, "The method
of forced enumeration for nondeterministic automata", Acta Informatica 26 (1988), 279-284.
-/

@[expose] public section

namespace Cslib.Complexity.Immerman

open Finset

/-! ### Iterated relations -/

section iterRel

variable {α : Type} {F : ℕ → α → α → Prop}

-- **No steps.**
private theorem iterRel_zero {m : ℕ} {x x' : α} : iterRel F m 0 x x' ↔ x' = x := Iff.rfl

-- **A first step.**
private theorem iterRel_succ {m k : ℕ} {x x' : α} :
    iterRel F m (k + 1) x x' ↔ ∃ t, F m x t ∧ iterRel F (m + 1) k t x' := Iff.rfl

-- **A last step.** `iterRel F m (k + 1) x x'` holds exactly when `iterRel F m k x t` and
-- `F (m + k) t x'` for some $t$.
private theorem iterRel_succ' : ∀ (k m : ℕ) (x x' : α),
    iterRel F m (k + 1) x x' ↔ ∃ t, iterRel F m k x t ∧ F (m + k) t x'
  | 0, m, x, x' => by simp [iterRel_succ, iterRel_zero]
  | k + 1, m, x, x' => by
    rw [iterRel_succ]
    simp only [iterRel_succ' k (m + 1)]
    constructor
    · rintro ⟨t, h1, t₂, h2, h3⟩
      exact ⟨t₂, iterRel_succ.2 ⟨t, h1, h2⟩, by rwa [show m + (k + 1) = m + 1 + k by omega]⟩
    · rintro ⟨t₂, h, h3⟩
      obtain ⟨t, h1, h2⟩ := iterRel_succ.1 h
      exact ⟨t, h1, t₂, h2, by rwa [show m + 1 + k = m + (k + 1) by omega]⟩

-- **Steps determined by the index.** If every step `F m _ y` sets $y = f(m + 1)$, then $k$
-- steps from $f(0)$ end exactly in $f(k)$.
theorem iterRel_const (f : ℕ → α) :
    ∀ k (x' : α), iterRel (fun m _ y => y = f (m + 1)) 0 k (f 0) x' ↔ x' = f k
  | 0, x' => iterRel_zero
  | k + 1, x' => by
    rw [iterRel_succ']
    simp only [iterRel_const f k, exists_eq_left, zero_add]

end iterRel

/-! ### Layers -/

variable (N : ℕ) (G : ℕ → ℕ → Prop) [DecidableRel G] (k0 : ℕ)

/-- **Layers of inductive counting.** `reachLayer N G k0 0 = {k0}`, and `reachLayer N G k0 (m + 1)`
is the set of nodes $v < N$ such that some $u \in$ `reachLayer N G k0 m` has $u = v$ or $G(u, v)$.
-/
def reachLayer : ℕ → Finset ℕ
  | 0 => {k0}
  | m + 1 => (range N).filter (fun v => ∃ u ∈ reachLayer m, u = v ∨ G u v)

variable {N G k0}

-- **Membership in the next layer.**
theorem mem_reachLayer_succ {m v : ℕ} :
    v ∈ reachLayer N G k0 (m + 1) ↔ v < N ∧ ∃ u ∈ reachLayer N G k0 m, u = v ∨ G u v := by
  simp [reachLayer]

-- **Layers are nodes.** If $k_0 < N$, every layer consists of nodes below $N$.
theorem reachLayer_subset_range (hk : k0 < N) : ∀ m, reachLayer N G k0 m ⊆ range N
  | 0 => by simpa [reachLayer] using hk
  | m + 1 => fun v hv => by simpa using (mem_reachLayer_succ.1 hv).1

-- **Layers increase.** If $k_0 < N$, then `reachLayer m ⊆ reachLayer (m + 1)`.
theorem reachLayer_mono (hk : k0 < N) (m : ℕ) : reachLayer N G k0 m ⊆ reachLayer N G k0 (m + 1) :=
  fun v hv => mem_reachLayer_succ.2
      ⟨by simpa using reachLayer_subset_range hk m hv, v, hv, Or.inl rfl⟩

-- **Layers increase.** If $k_0 < N$ and $m \le m'$, then `reachLayer m ⊆ reachLayer m'`.
private theorem reachLayer_mono' (hk : k0 < N) {m m' : ℕ} (h : m ≤ m') :
    reachLayer N G k0 m ⊆ reachLayer N G k0 m' := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m' _ ih => exact ih.trans (reachLayer_mono hk m')

-- **A layer that repeats stays.** If `reachLayer m = reachLayer (m + 1)`, then
-- `reachLayer (m + d) = reachLayer m`.
private theorem reachLayer_stay {m : ℕ} (h : reachLayer N G k0 m = reachLayer N G k0 (m + 1)) :
    ∀ d, reachLayer N G k0 (m + d) = reachLayer N G k0 m
  | 0 => rfl
  | d + 1 => by
    have ih := reachLayer_stay h d
    rw [show m + (d + 1) = (m + d) + 1 by omega]
    rw [h]
    simp only [reachLayer]
    rw [ih]

-- **Layers that keep growing.** If the first $m$ layers each differ from the next, then
-- `reachLayer m` has more than $m$ elements.
private theorem card_reachLayer_of_growing (hk : k0 < N) :
    ∀ m, (∀ m' < m, reachLayer N G k0 m' ≠ reachLayer N G k0 (m' + 1)) → m + 1 ≤
        (reachLayer N G k0 m).card
  | 0, _ => by simp [reachLayer]
  | m + 1, h => by
    have ih := card_reachLayer_of_growing hk m (fun m' hm' => h m' (by omega))
    have hss : reachLayer N G k0 m ⊂ reachLayer N G k0 (m + 1) :=
      Finset.ssubset_iff_subset_ne.2 ⟨reachLayer_mono hk m, h m (by omega)⟩
    have := Finset.card_lt_card hss
    omega

-- **The layers stabilize by $N$.** If $k_0 < N$, then `reachLayer N = reachLayer (N + 1)`.
theorem reachLayer_stable (hk : k0 < N) : reachLayer N G k0 N = reachLayer N G k0 (N + 1) := by
  by_cases h : ∃ m ≤ N, reachLayer N G k0 m = reachLayer N G k0 (m + 1)
  · obtain ⟨m, hm, e⟩ := h
    have h1 := reachLayer_stay e (N - m)
    have h2 := reachLayer_stay e (N + 1 - m)
    rw [show m + (N - m) = N by omega] at h1
    rw [show m + (N + 1 - m) = N + 1 by omega] at h2
    rw [h1, h2]
  · simp only [not_exists, not_and] at h
    have h1 := card_reachLayer_of_growing hk N (fun m' hm' => h m' hm'.le)
    have h2 := Finset.card_le_card (reachLayer_subset_range (G := G) hk N)
    simp at h2
    omega

-- **The last layer is the reachable set.** If $k_0 < N$, then $u \in$ `reachLayer N G k0 N` exactly
-- when $u$ is reachable from $k_0$ by edges $G(a, b)$ with $b < N$.
theorem mem_reachLayer_iff (hk : k0 < N) {u : ℕ} :
    u ∈ reachLayer N G k0 N ↔ Relation.ReflTransGen (fun a b => b < N ∧ G a b) k0 u := by
  constructor
  · have key : ∀ m u, u ∈ reachLayer N G k0 m →
        Relation.ReflTransGen (fun a b => b < N ∧ G a b) k0 u := by
      intro m
      induction m with
      | zero => intro u hu; rw [reachLayer, Finset.mem_singleton] at hu; subst hu; exact .refl
      | succ m ih =>
        intro u hu
        obtain ⟨hu, a, ha, e | e⟩ := mem_reachLayer_succ.1 hu
        · subst e; exact ih a ha
        · exact (ih a ha).tail ⟨hu, e⟩
    exact key N u
  · intro h
    induction h with
    | refl => exact reachLayer_mono' hk (Nat.zero_le N) (by simp [reachLayer])
    | tail _ hab ih =>
      rw [reachLayer_stable hk]
      exact mem_reachLayer_succ.2 ⟨hab.1, _, ih, Or.inr hab.2⟩

/-! ### The loops of inductive counting -/

variable (N G k0) in
-- **Guessed paths.** $k$ steps of "move to a node $y < N$ equal to the current node or joined to
-- it by an edge", starting from $k_0$, end exactly in the nodes of `reachLayer k`.
theorem iterRel_path : ∀ k x',
    iterRel (fun _ x y => y < N ∧ (x = y ∨ G x y)) 0 k k0 x' ↔ x' ∈ reachLayer N G k0 k
  | 0, x' => by simp [iterRel_zero, reachLayer]
  | k + 1, x' => by
    rw [iterRel_succ', mem_reachLayer_succ]
    simp only [iterRel_path k]
    constructor
    · rintro ⟨t, ht, hx, h⟩; exact ⟨hx, t, ht, h⟩
    · rintro ⟨hx, t, ht, h⟩; exact ⟨t, ht, hx, h⟩

-- **Counting a set.** $k$ steps adding $1$ at each index in $T$ add the number of indices
-- below $k$ in $T$.
theorem iterRel_count (T : Finset ℕ) : ∀ k (x x' : ℕ),
    iterRel (fun m x y => y = x + if m ∈ T then 1 else 0) 0 k x x' ↔
      x' = x + ((range k).filter (· ∈ T)).card
  | 0, x, x' => by simp [iterRel_zero]
  | k + 1, x, x' => by
    rw [iterRel_succ']
    simp only [iterRel_count T k, exists_eq_left, zero_add, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; omega
    · rfl

/-- **One step of a guessing count.** `flagStep D p m a b`: either $b = a$, or $m \in D$ and $b$
adds $1$ to the count $a_1$ and sets the flag to $a_2 \lor p(m)$, for a Boolean test $p$. -/
def flagStep (D : Finset ℕ) (p : ℕ → Bool) (m : ℕ) (a b : ℕ × Bool) : Prop :=
  b = a ∨ (m ∈ D ∧ b = (a.1 + 1, a.2 || p m))

-- **Guessing counts.** $k$ steps of `flagStep D p` from $(0, \mathrm{false})$ end exactly in the
-- pairs $(|T|, \exists u \in T, p(u) = \mathrm{true})$ for the subsets $T$ of the indices below
-- $k$ in $D$.
theorem iterRel_flag (D : Finset ℕ) (p : ℕ → Bool) :
    ∀ k (b : ℕ × Bool), iterRel (flagStep D p) 0 k (0, false) b ↔
      ∃ T ⊆ (range k).filter (· ∈ D), b = (T.card, decide (∃ u ∈ T, p u = true))
  | 0, b => by
    simp only [iterRel_zero, range_zero, filter_empty, subset_empty, exists_eq_left, card_empty,
      notMem_empty, false_and, exists_false, decide_false]
  | k + 1, b => by
    have hmem : ∀ {u j : ℕ}, u ∈ (range j).filter (· ∈ D) ↔ u < j ∧ u ∈ D := by
      intro u j; rw [mem_filter, mem_range]
    rw [iterRel_succ']
    simp only [iterRel_flag D p k, zero_add]
    constructor
    · rintro ⟨a, ⟨T, hT, rfl⟩, h | ⟨hkD, rfl⟩⟩
      · refine ⟨T, fun u hu => ?_, h⟩
        have := hmem.1 (hT hu)
        exact hmem.2 ⟨by omega, this.2⟩
      · have hkT : k ∉ T := fun h => by have := hmem.1 (hT h); omega
        refine ⟨insert k T, fun u hu => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hu with rfl | hu
          · exact hmem.2 ⟨by omega, hkD⟩
          · have := hmem.1 (hT hu)
            exact hmem.2 ⟨by omega, this.2⟩
        · rw [Finset.card_insert_of_notMem hkT]
          refine Prod.ext rfl (Bool.eq_iff_iff.2 ?_)
          simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, exists_eq_or_imp]
          exact or_comm
    · rintro ⟨T, hT, rfl⟩
      by_cases hkT : k ∈ T
      · have hkD : k ∈ D := (hmem.1 (hT hkT)).2
        refine ⟨((T.erase k).card, decide (∃ u ∈ T.erase k, p u = true)), ⟨T.erase k, ?_, rfl⟩,
          Or.inr ⟨hkD, ?_⟩⟩
        · intro u hu
          obtain ⟨hne, hu⟩ := Finset.mem_erase.1 hu
          have := hmem.1 (hT hu)
          exact hmem.2 ⟨by omega, this.2⟩
        · have hc := Finset.card_erase_add_one hkT
          refine Prod.ext (by simp only; omega) (Bool.eq_iff_iff.2 ?_)
          simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_erase]
          constructor
          · rintro ⟨u, hu, hp⟩
            by_cases e : u = k
            · subst e; exact Or.inr hp
            · exact Or.inl ⟨u, ⟨e, hu⟩, hp⟩
          · rintro (⟨u, ⟨_, hu⟩, hp⟩ | hp)
            · exact ⟨u, hu, hp⟩
            · exact ⟨k, hkT, hp⟩
      · refine ⟨_, ⟨T, fun u hu => ?_, rfl⟩, Or.inl rfl⟩
        have := hmem.1 (hT hu)
        have hne : u ≠ k := fun e => hkT (e ▸ hu)
        exact hmem.2 ⟨by omega, this.2⟩

-- **A full guess.** If every element of $T$ is an element of $D$ below $N$ and $T$ has as many
-- elements as $D$, then $T = D$.
theorem eq_of_subset_filter {D T : Finset ℕ} (hT : T ⊆ (range N).filter (· ∈ D))
    (hc : T.card = D.card) : T = D :=
  Finset.eq_of_subset_of_card_le (fun _ hu => (Finset.mem_filter.1 (hT hu)).2) hc.symm.le

end Cslib.Complexity.Immerman
