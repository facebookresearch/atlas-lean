/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.CountingCookLevin.Extra
public import CSLibExt.Computability.Complexity.CookLevin.Assembly
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Defs

/-!
# Counting Cook–Levin: parsimony of the tableau formula with uniqueness clauses

For an encoding `E` of a machine `M`, an input prefix `x`, allowed certificate symbols `Ys`, an
accept symbol `acc` and bounds `m`, `T`, the formula `phiC` is the Cook–Levin tableau formula
`Assembly.Phi` followed by the uniqueness clauses `extra`. Its satisfying assignments over the
`V = (T + 1) W` tableau variables are exactly the one-hot images `Enc.runAsg` of the accepting
runs on `x ++ y` with `|x ++ y| = m` and every symbol of `y` in `Ys`, one for each such `y`
(`satCount_phiC`).

* `extra_complete`: the run assignment of any input of full length satisfies `extra`.
* `phiC_sound`: a satisfying assignment is the run assignment of an accepted full-length
  certificate.
* `satCount_phiC`: the number of satisfying assignments is the number of such certificates.
-/

@[expose] public section

namespace Cslib.Complexity.CountingCookLevin

open MetaMathlibExt Turing Cslib.Complexity.DenseSAT Cslib.Complexity.CookLevin
  Cslib.Complexity.CookLevin.Situation Cslib.Complexity.CookLevin.Assembly
  MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

/-! ## Clause semantics -/

theorem cnfSat_flatMap {α : Type} {l : List α} {f : α → CNF} {a : List Bool} :
    cnfSat (l.flatMap f) a ↔ ∀ i ∈ l, cnfSat (f i) a := by
  simp only [cnfSat, List.mem_flatMap]
  exact ⟨fun h i hi c hc => h c ⟨i, hi, hc⟩, fun h c ⟨i, hi, hc⟩ => h i hi c hc⟩

theorem negPair_faithful {V p q : ℕ} (hp : p < V) (hq : q < V) :
    Faithful V [(p, false), (q, false)] :=
  faithful_of_pol
    (fun r b h => by
      simp only [List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h
      · exact hp
      · exact hq
      · simp at h)
    (fun r b b' h h' => by
      simp only [List.mem_cons, Prod.mk.injEq] at h h'
      rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h <;> rcases h' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h' <;>
        simp_all)

theorem negPair_complete {V p q : ℕ} {a : List Bool} (hp : p < V) (hq : q < V)
    (h : a[p]? = some false ∨ a[q]? = some false) : clauseSat (negPair V p q) a := by
  refine (clauseSat_iff (negPair_faithful hp hq)).2 ?_
  rcases h with h | h
  · exact ⟨p, false, by simp, h⟩
  · exact ⟨q, false, by simp, h⟩

theorem negPair_sound {V p q : ℕ} {a : List Bool} (h : clauseSat (negPair V p q) a) :
    a[p]? = some false ∨ a[q]? = some false := by
  obtain ⟨r, b, hr, ha⟩ := clauseSat_dense h
  simp only [List.mem_cons, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hr
  · exact Or.inl ha
  · exact Or.inr ha
  · simp at hr

theorem negUnit_complete {V p : ℕ} {a : List Bool} (hp : p < V) (h : a[p]? = some false) :
    clauseSat (negUnit V p) a :=
  (clauseSat_iff (faithful_single hp)).2 ⟨p, false, List.mem_singleton.2 rfl, h⟩

theorem negUnit_sound {V p : ℕ} {a : List Bool} (h : clauseSat (negUnit V p) a) :
    a[p]? = some false := by
  obtain ⟨r, b, hr, ha⟩ := clauseSat_dense h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hr)
  exact ha

theorem blockPairs_sat {V b z : ℕ} {a : List Bool} (hV : ∀ u < z, b + u < V)
    (h : ∀ u w, u < w → w < z → a[b + u]? = some false ∨ a[b + w]? = some false) :
    cnfSat (blockPairs V b z) a := by
  intro c hc
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.1 hc
  rw [List.mem_range] at hi
  have hz : 0 < z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at hi
    · exact hz
  split_ifs at hc with hlt
  · rw [List.mem_singleton.1 hc]
    have hw : i % z < z := Nat.mod_lt _ hz
    exact negPair_complete (hV _ (lt_trans hlt hw)) (hV _ hw) (h _ _ hlt hw)
  · simp at hc

/-! ## Reading the uniqueness clauses back -/

section Read

variable {L : Family.Layout} {A0 k0 T H nx pn : ℕ} {a : List Bool}

theorem extra_lab (h : cnfSat (extra L A0 k0 T H nx pn) a) {t u w : ℕ} (ht : t ≤ T)
    (huw : u ≠ w) (hu : u < A0) (hw : w < A0) :
    a[L.xIdx H t u]? = some false ∨ a[L.xIdx H t w]? = some false := by
  have e : ∀ v, L.xIdx H t 0 + v = L.xIdx H t v := fun v => by simp [Family.Layout.xIdx]
  have key : ∀ u w, u < w → w < A0 →
      a[L.xIdx H t u]? = some false ∨ a[L.xIdx H t w]? = some false := by
    intro u w huw hw
    have hm := mem_blockPairs (V := L.numVars T H) (b := L.xIdx H t 0) huw hw
    rw [e, e] at hm
    refine negPair_sound (V := L.numVars T H) (h _ ?_)
    simp only [extra, rowPairs, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨t, by omega, Or.inl hm⟩
  rcases Nat.lt_or_gt_of_ne huw with hlt | hlt
  · exact key u w hlt hw
  · exact (key w u hlt hu).symm

theorem extra_sit (h : cnfSat (extra L A0 k0 T H nx pn) a) {t u w : ℕ} (ht : t ≤ T)
    (huw : u ≠ w) (hu : u < L.A - A0) (hw : w < L.A - A0) :
    a[L.xIdx H t (A0 + u)]? = some false ∨ a[L.xIdx H t (A0 + w)]? = some false := by
  have e : ∀ v, L.xIdx H t A0 + v = L.xIdx H t (A0 + v) := fun v => by
    simp [Family.Layout.xIdx, Nat.add_assoc]
  have key : ∀ u w, u < w → w < L.A - A0 →
      a[L.xIdx H t (A0 + u)]? = some false ∨ a[L.xIdx H t (A0 + w)]? = some false := by
    intro u w huw hw
    have hm := mem_blockPairs (V := L.numVars T H) (b := L.xIdx H t A0) huw hw
    rw [e, e] at hm
    refine negPair_sound (V := L.numVars T H) (h _ ?_)
    simp only [extra, rowPairs, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨t, by omega, Or.inr (Or.inl hm)⟩
  rcases Nat.lt_or_gt_of_ne huw with hlt | hlt
  · exact key u w hlt hw
  · exact (key w u hlt hu).symm

theorem base_cell (L : Family.Layout) {H : ℕ} (t b u : ℕ) :
    L.xIdx H t (L.A + b * L.g) + u = L.cIdx H t (b / H) (b % H) u := by
  unfold Family.Layout.xIdx Family.Layout.cIdx
  rw [Nat.div_add_mod' b H]
  omega

theorem extra_cell (h : cnfSat (extra L A0 k0 T H nx pn) a) {t k j u w : ℕ} (ht : t ≤ T)
    (hk : k < L.KK) (hj : j < H) (huw : u ≠ w) (hu : u < L.g) (hw : w < L.g) :
    a[L.cIdx H t k j u]? = some false ∨ a[L.cIdx H t k j w]? = some false := by
  set b := k * H + j with hb
  have hbH : b < L.KK * H := by
    have := Nat.mul_le_mul_right H (show k + 1 ≤ L.KK by omega)
    rw [Nat.add_one_mul] at this; omega
  have hH : 0 < H := by omega
  have hk' : b / H = k := by
    rw [hb, Nat.add_comm, Nat.add_mul_div_right _ _ hH, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hj' : b % H = j := by
    rw [hb, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have key : ∀ u w, u < w → w < L.g →
      a[L.cIdx H t k j u]? = some false ∨ a[L.cIdx H t k j w]? = some false := by
    intro u w huw hw
    have hm := mem_blockPairs (V := L.numVars T H) (b := L.xIdx H t (L.A + b * L.g)) huw hw
    rw [base_cell, base_cell, hk', hj'] at hm
    refine negPair_sound (V := L.numVars T H) (h _ ?_)
    simp only [extra, rowPairs, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨t, by omega, Or.inr (Or.inr ⟨b, hbH, hm⟩)⟩
  rcases Nat.lt_or_gt_of_ne huw with hlt | hlt
  · exact key u w hlt hw
  · exact (key w u hlt hu).symm

theorem extra_sit0 (h : cnfSat (extra L A0 k0 T H nx pn) a) {i : ℕ} (hi : i < L.A - A0) :
    a[L.xIdx H 0 (A0 + i)]? = some false := by
  refine negUnit_sound (V := L.numVars T H) (h _ ?_)
  simp only [extra, sitUnits, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr (Or.inl ⟨i, hi, rfl⟩)

theorem extra_cert (h : cnfSat (extra L A0 k0 T H nx pn) a) {i : ℕ} (hi : i < pn) :
    a[L.cIdx H 0 k0 (nx + i) 0]? = some false := by
  refine negUnit_sound (V := L.numVars T H) (h _ ?_)
  simp only [extra, certUnits, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

end Read

/-! ## Positions of the tableau -/

theorem row_le {L : Family.Layout} {T H t p : ℕ} (hp : p < L.numVars T H)
    (hge : t * L.rowW H ≤ p) : t ≤ T := by
  by_contra h
  have := Nat.mul_le_mul_right (L.rowW H) (show T + 1 ≤ t by omega)
  unfold Family.Layout.numVars at hp
  omega

theorem xIdx_lt_numVars {L : Family.Layout} {T H t u : ℕ} (ht : t ≤ T) (hu : u < L.rowW H) :
    L.xIdx H t u < L.numVars T H := by
  refine lt_numVars ht ?_
  unfold Family.Layout.xIdx
  rw [Nat.succ_mul]
  omega

theorem cell_decomp {L : Family.Layout} {H r : ℕ} (hA : L.A ≤ r) (hr : r < L.rowW H)
    (hg : 0 < L.g) :
    ∃ k j x, k < L.KK ∧ j < H ∧ x < L.g ∧ ∀ t, L.xIdx H t r = L.cIdx H t k j x := by
  set q := r - L.A with hq
  have hW : L.rowW H = L.A + L.KK * H * L.g := by unfold Family.Layout.rowW; ring
  have hq' : q < L.KK * H * L.g := by omega
  have hb : q / L.g < L.KK * H := (Nat.div_lt_iff_lt_mul hg).2 hq'
  have hH : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [h0, Nat.mul_zero] at hb; exact absurd hb (Nat.not_lt_zero _)
    · exact h0
  refine ⟨q / L.g / H, q / L.g % H, q % L.g, (Nat.div_lt_iff_lt_mul hH).2 hb, Nat.mod_lt _ hH,
    Nat.mod_lt _ hg, fun t => ?_⟩
  unfold Family.Layout.xIdx Family.Layout.cIdx
  rw [Nat.div_add_mod' (q / L.g) H]
  have := Nat.div_add_mod' q L.g
  omega

end Cslib.Complexity.CountingCookLevin

namespace Cslib.Complexity.CookLevin.Situation.Enc

open MetaMathlibExt Turing Cslib.Complexity.DenseSAT Cslib.Complexity.CookLevin
  Cslib.Complexity.CookLevin.Situation Cslib.Complexity.CookLevin.Assembly
  MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete
open Cslib.Complexity.CountingCookLevin

variable {M : FinTM2} (E : Enc M)

/-! ## The run assignment -/

theorem ra_false {s : List (M.Γ M.k₀)} {T H p : ℕ} (hp : p < E.layout.numVars T H)
    (h : ¬ E.RunLit s H p) : (E.runAsg s T H)[p]? = some false :=
  E.runAsg_get hp false (iff_of_false Bool.false_ne_true h)

theorem not_lit_s0 (s : List (M.Γ M.k₀)) {H i : ℕ} (hi : i < E.N) :
    ¬ E.RunLit s H (E.layout.xIdx H 0 (E.A0 + i)) := by
  rintro ⟨t', h⟩
  have hA : E.A0 + i < E.layout.A := by change E.A0 + i < E.A0 + E.N; omega
  have hg := E.run_good s t'
  rcases h with h | ⟨k, hk, j, hj, h⟩ | h
  · have h1 := (xIdx_inj hA (E.code_lt _) h).2
    have h2 : E.code (runI M (initList M s) t') < E.A0 := E.lc_lt _
    omega
  · exact xIdx_ne_cIdx hA hk hj (E.cell_lt _ hg k j) h
  · have := (xIdx_inj hA (E.sa_lt (E.sitIdx_spec _ hg).1) h).1
    omega

theorem cell0_pos (s : List (M.Γ M.k₀)) {j : ℕ} (hj : j < s.length) :
    E.cell (runI M (initList M s) 0) (E.kc M.k₀) j ≠ 0 := by
  change E.cell (initList M s) (E.kc M.k₀) j ≠ 0
  rw [E.cell0_k₀, List.getElem?_eq_getElem hj]
  obtain ⟨i, hi⟩ := E.input_mem s[j]
  change E.enc M.k₀ s[j] ≠ 0
  rw [← hi, E.enc_dec]
  omega

theorem layout_A_sub : E.layout.A - E.A0 = E.N := by
  change E.A0 + E.N - E.A0 = E.N
  omega

/-- **The run assignment satisfies the uniqueness clauses.** Let $E$ be an encoding of a machine
$M$ with input stack $k_0$, let $s$ be an input of $M$ and let $T, H, n_x, p_n \in \mathbb{N}$
with $n_x + p_n \le |s|$ and $n_x + p_n \le H$. Then the run assignment of $s$ for $T$ and $H$
(true exactly on the variables of the true run) satisfies the uniqueness clauses of the layout of
$E$ for the number $A_0$ of (label, state) codes, the stack number of $k_0$, $T$, $H$, $n_x$ and
$p_n$. -/
theorem extra_complete (s : List (M.Γ M.k₀)) {T H nx pn : ℕ} (hlen : nx + pn ≤ s.length)
    (hH : nx + pn ≤ H) :
    cnfSat (extra E.layout E.A0 (E.kc M.k₀) T H nx pn) (E.runAsg s T H) := by
  have hg := E.g_pos
  have hNA := E.layout_A_sub
  have hA0 : E.layout.A = E.A0 + E.N := rfl
  have hAW : E.layout.A ≤ E.layout.rowW H := A_le_rowW H
  simp only [extra, cnfSat_append, cnfSat_flatMap, List.mem_range]
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have ht' : t ≤ T := by omega
    simp only [rowPairs, cnfSat_append, cnfSat_flatMap, List.mem_range]
    refine ⟨?_, ?_, fun b hb => ?_⟩
    · have e : ∀ v, E.layout.xIdx H t 0 + v = E.layout.xIdx H t v := fun v => by
        simp [Family.Layout.xIdx]
      refine blockPairs_sat (fun u hu => ?_) (fun u w huw hw => ?_)
      · rw [e]; exact E.xIdx_lt ht' hu
      · rw [e, e]
        by_cases hcu : u = E.code (runI M (initList M s) t)
        · right
          exact E.ra_false (E.xIdx_lt ht' hw) fun hr => by
            have := (E.lit_x s (t := t) hw).1 hr; omega
        · left
          exact E.ra_false (E.xIdx_lt ht' (by omega)) fun hr =>
            hcu ((E.lit_x s (t := t) (by omega)).1 hr)
    · have e : ∀ v, E.layout.xIdx H t E.A0 + v = E.layout.xIdx H t (E.A0 + v) := fun v => by
        simp [Family.Layout.xIdx, Nat.add_assoc]
      refine blockPairs_sat (fun u hu => ?_) (fun u w huw hw => ?_)
      · rw [e]; exact xIdx_lt_numVars ht' (by omega)
      · rw [e, e]
        rw [hNA] at hw
        have hb1 : E.layout.xIdx H t (E.A0 + u) < E.layout.numVars T H :=
          xIdx_lt_numVars ht' (by omega)
        have hb2 : E.layout.xIdx H t (E.A0 + w) < E.layout.numVars T H :=
          xIdx_lt_numVars ht' (by omega)
        cases t with
        | zero => exact Or.inl (E.ra_false hb1 (E.not_lit_s0 s (by omega)))
        | succ t' =>
          by_cases hcu : u = E.sitIdx (runI M (initList M s) t')
          · right
            exact E.ra_false hb2 fun hr => by
              have := (E.lit_s s (H := H) (t := t') hw).1 hr; omega
          · left
            exact E.ra_false hb1 fun hr =>
              hcu ((E.lit_s s (H := H) (t := t') (show u < E.N by omega)).1 hr)
    · have hH0 : 0 < H := by
        rcases Nat.eq_zero_or_pos H with h0 | h0
        · rw [h0, Nat.mul_zero] at hb; omega
        · exact h0
      have hk : b / H < E.KK :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
      have hj : b % H < H := Nat.mod_lt _ hH0
      have hgg : E.layout.g = E.g := rfl
      refine blockPairs_sat (fun u hu => ?_) (fun u w huw hw => ?_)
      · rw [base_cell]; exact E.cIdx_lt ht' hk hj hu
      · rw [base_cell, base_cell]
        by_cases hcu : u = E.cell (runI M (initList M s) t) (b / H) (b % H)
        · right
          exact E.ra_false (E.cIdx_lt ht' hk hj hw) fun hr => by
            have := (E.lit_c s (t := t) hk hj hw).1 hr; omega
        · left
          exact E.ra_false (E.cIdx_lt ht' hk hj (by omega)) fun hr =>
            hcu ((E.lit_c s (t := t) hk hj (by omega)).1 hr)
  · intro c hc
    simp only [sitUnits, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    rw [hNA] at hi
    exact negUnit_complete (xIdx_lt_numVars (Nat.zero_le T) (by omega))
      (E.ra_false (xIdx_lt_numVars (Nat.zero_le T) (by omega)) (E.not_lit_s0 s hi))
  · intro c hc
    simp only [certUnits, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    have hk0 := E.kc_lt M.k₀
    have hlt : E.layout.cIdx H 0 (E.kc M.k₀) (nx + i) 0 < E.layout.numVars T H :=
      E.cIdx_lt (Nat.zero_le T) hk0 (by omega) hg
    exact negUnit_complete hlt (E.ra_false hlt fun hr =>
      E.cell0_pos s (j := nx + i) (by omega) ((E.lit_c s (t := 0) hk0 (by omega) hg).1 hr).symm)

end Cslib.Complexity.CookLevin.Situation.Enc

namespace Cslib.Complexity.CountingCookLevin

open MetaMathlibExt Turing Cslib.Complexity.DenseSAT Cslib.Complexity.CookLevin
  Cslib.Complexity.CookLevin.Situation Cslib.Complexity.CookLevin.Assembly
  MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete

/-! ## The counting formula -/

section Count

variable {M : FinTM2} (E : Situation.Enc M)

/-- **The counting Cook–Levin formula.** Let $E$ be an encoding of a machine $M$ with input stack
$k_0$ and window depth $d$, let $x$ and $Y$ be lists of input symbols, let $\mathit{acc}$ be an
output symbol and let $m, T \in \mathbb{N}$, with stack cap $H = m + (T + 1) d + 1$. The formula
is the Cook–Levin tableau formula $\Phi_E(x, Y, \mathit{acc}, m, T)$ followed by the uniqueness
clauses of the layout of $E$ for the number $A_0$ of (label, state) codes of $E$, the stack number
of $k_0$, $T$, $H$, $n_x = |x|$ and $p_n = m - |x|$. -/
noncomputable def phiC (x Ys : List (M.Γ M.k₀)) (acc : M.Γ M.k₁) (m T : ℕ) : CNF :=
  Phi E x Ys acc m T ++
    extra E.layout E.A0 (E.kc M.k₀) T (capH m T (depth M)) x.length (m - x.length)

/-- **Accepted full-length certificates.** For an encoding $E$ of a machine $M$, lists $x$ and $Y$
of input symbols, an output symbol $\mathit{acc}$ and $m, T \in \mathbb{N}$, the set of lists $y$
of input symbols, all in $Y$, with $|x y| = m$ such that the idle-extended run of $M$ from the
initial configuration on $x y$ is, after $T$ steps, accepting for $\mathit{acc}$: halted, in the
initial state, with $\mathit{acc}$ on top of the output stack. -/
def certSet (x Ys : List (M.Γ M.k₀)) (acc : M.Γ M.k₁) (m T : ℕ) : Set (List (M.Γ M.k₀)) :=
  {y | (∀ z ∈ y, z ∈ Ys) ∧ (x ++ y).length = m ∧ Accepts M (runI M (initList M (x ++ y)) T) acc}

theorem phiC_complete {x y Ys : List (M.Γ M.k₀)} {acc : M.Γ M.k₁} {m T : ℕ}
    (hy : ∀ z ∈ y, z ∈ Ys) (hl : (x ++ y).length = m)
    (hA : Accepts M (runI M (initList M (x ++ y)) T) acc) :
    cnfSat (phiC E x Ys acc m T) (E.runAsg (x ++ y) T (capH m T (depth M))) := by
  obtain ⟨-, hu, hs, hsh, hI, hac⟩ := E.accept_complete hy hl.le hA
  have hxm : x.length ≤ m := by rw [← hl, List.length_append]; omega
  have hmH : m < capH m T (depth M) := by unfold capH; omega
  simp only [phiC, Phi, cnfSat_append]
  exact ⟨⟨hac, hsh, hs, hu, hI⟩, E.extra_complete _ (by omega) (by omega)⟩

theorem phiC_sound {x Ys : List (M.Γ M.k₀)} {acc : M.Γ M.k₁} {m T : ℕ} {a : List Bool}
    (hx : x.length ≤ m) (hacc : ∃ i, E.dec M.k₁ i = acc)
    (hlen : a.length = E.layout.numVars T (capH m T (depth M)))
    (h : cnfSat (phiC E x Ys acc m T) a) :
    ∃ y, (∀ z ∈ y, z ∈ Ys) ∧ (x ++ y).length = m ∧
      Accepts M (runI M (initList M (x ++ y)) T) acc ∧
      a = E.runAsg (x ++ y) T (capH m T (depth M)) := by
  simp only [phiC, Phi, cnfSat_append] at h
  obtain ⟨⟨hA, hsh, hsd, hup, hI⟩, hX⟩ := h
  obtain ⟨y, hy, hl, hrow⟩ := E.rows_of_initFamily hx hup hsd hsh hI
  set H := capH m T (depth M) with hHdef
  set V := E.layout.numVars T H with hV
  set s := x ++ y with hs
  have hdH := depth_le_capH M m T
  have hmH : m < H := by rw [hHdef]; unfold capH; omega
  have hg := E.g_pos
  have hA0 : E.layout.A = E.A0 + E.N := rfl
  have hNA := E.layout_A_sub
  have hW : 0 < E.layout.rowW H := by
    have := E.A0_two
    unfold Family.Layout.rowW; omega
  have hsit : ∀ t < T,
      Tr a (E.layout.xIdx H (t + 1) (E.A0 + E.sitIdx (runI M (initList M s) t))) :=
    fun t ht => E.sd_step_run s hsd ht hdH (hrow t ht.le).1 (hrow t ht.le).2
  have tru : ∀ {p}, Tr a p → a[p]? = some false → False := fun h1 h2 => by
    unfold Tr at h1; rw [h1] at h2; simp at h2
  -- every variable of the true run is true
  have forced : ∀ p < V, E.RunLit s H p → Tr a p := by
    intro p hp ⟨t, hp'⟩
    rcases hp' with rfl | ⟨k, hk, j, hj, rfl⟩ | rfl
    · exact (hrow t (row_le hp (by unfold Family.Layout.xIdx; omega))).1
    · exact (hrow t (row_le hp (by unfold Family.Layout.cIdx; omega))).2 k hk j hj
    · have ht := row_le (t := t + 1) hp (by unfold Family.Layout.xIdx; omega)
      exact hsit t (by omega)
  -- every true variable belongs to the true run
  have unforced : ∀ p < V, Tr a p → E.RunLit s H p := by
    intro p hp htr
    obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < E.layout.rowW H ∧ p = E.layout.xIdx H t r :=
      ⟨p / E.layout.rowW H, p % E.layout.rowW H, Nat.mod_lt _ hW,
        (Nat.div_add_mod' p (E.layout.rowW H)).symm⟩
    have ht : t ≤ T := row_le hp (by unfold Family.Layout.xIdx; omega)
    by_cases h1 : r < E.A0
    · have hc := (hrow t ht).1
      have hcl : E.code (runI M (initList M s) t) < E.A0 := E.lc_lt _
      by_contra hne
      have hru : r ≠ E.code (runI M (initList M s) t) := fun e => hne ((E.lit_x s h1).2 e)
      rcases extra_lab hX ht hru h1 hcl with h2 | h2
      · exact tru htr h2
      · exact tru hc h2
    by_cases h2 : r < E.layout.A
    · obtain ⟨i, rfl⟩ : ∃ i, r = E.A0 + i := ⟨r - E.A0, by omega⟩
      have hi : i < E.N := by omega
      cases t with
      | zero => exact absurd (extra_sit0 hX (by rw [hNA]; exact hi)) (tru htr)
      | succ t' =>
        have hc := hsit t' (by omega)
        have hsl : E.sitIdx (runI M (initList M s) t') < E.N :=
          (E.sitIdx_spec _ (E.run_good s t')).1
        by_contra hne
        have hru : i ≠ E.sitIdx (runI M (initList M s) t') := fun e => hne ((E.lit_s s hi).2 e)
        rcases extra_sit hX ht hru (by rw [hNA]; exact hi) (by rw [hNA]; exact hsl) with h3 | h3
        · exact tru htr h3
        · exact tru hc h3
    · obtain ⟨k, j, x', hk, hj, hx', hd⟩ := cell_decomp (by omega) hr hg
      rw [hd t] at htr ⊢
      have hc := (hrow t ht).2 k hk j hj
      have hcl : E.cell (runI M (initList M s) t) k j < E.g := E.cell_lt _ (E.run_good s t) k j
      by_contra hne
      have hru : x' ≠ E.cell (runI M (initList M s) t) k j := fun e =>
        hne ((E.lit_c s hk hj hx').2 e)
      rcases extra_cell hX ht hk hj hru hx' hcl with h3 | h3
      · exact tru htr h3
      · exact tru hc h3
  -- the assignment is the run assignment
  have hrun : a = E.runAsg s T H := by
    apply List.ext_getElem?
    intro p
    by_cases hp : p < V
    · have hpa : p < a.length := by rw [hlen]; exact hp
      have hget : a[p]? = some a[p] := List.getElem?_eq_getElem hpa
      rw [hget]
      cases hb : a[p] with
      | true =>
        have htr : Tr a p := by unfold Tr; rw [hget, hb]
        exact (E.runAsg_get hp true (iff_of_true rfl (unforced p hp htr))).symm
      | false =>
        refine (E.runAsg_get hp false (iff_of_false Bool.false_ne_true fun hr => ?_)).symm
        have htr := forced p hp hr
        unfold Tr at htr
        rw [hget, hb] at htr
        simp at htr
    · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [E.runAsg_length]; omega)]
  -- the certificate has full length
  have hlm : s.length = m := by
    by_contra hne
    have hlt : s.length < m := lt_of_le_of_ne hl hne
    have hxj : x.length ≤ s.length := by rw [hs, List.length_append]; omega
    have hc0 : E.cell (runI M (initList M s) 0) (E.kc M.k₀) s.length = 0 := by
      change E.cell (initList M s) (E.kc M.k₀) s.length = 0
      rw [E.cell0_k₀, List.getElem?_eq_none le_rfl]
      rfl
    have htr := (hrow 0 (Nat.zero_le _)).2 (E.kc M.k₀) (E.kc_lt _) s.length (by omega)
    rw [hc0] at htr
    have hf := extra_cert hX (i := s.length - x.length) (by omega)
    rw [show x.length + (s.length - x.length) = s.length by omega] at hf
    exact tru htr hf
  -- the run accepts
  have hacs : Accepts M (runI M (initList M s) T) acc := by
    obtain ⟨hc, hr⟩ := hrow T le_rfl
    have hgood := E.run_good s T
    generalize runI M (initList M s) T = c at hc hr hgood
    have h1 : E.code c = E.acode := E.acc_code hA (E.lc_lt _) hc
    have h2 : (c.l, c.var) = ((none : Option M.Λ), M.initialState) := by
      have := congrArg E.ld h1
      simpa only [Enc.code, Enc.acode, E.ld_lc] using this
    obtain ⟨h2l, h2v⟩ := Prod.mk.inj h2
    have hH : 0 < H := by omega
    have h3 := E.acc_cell hA (E.cell_lt c hgood _ _) (hr _ (E.kc_lt M.k₁) 0 hH)
    rw [E.cell_kc] at h3
    obtain ⟨i, rfl⟩ := hacc
    refine ⟨h2l, h2v, ?_⟩
    rw [List.head?_eq_getElem?]
    cases hz : (c.stk M.k₁)[0]? with
    | none => rw [hz, E.enc_dec] at h3; simp at h3
    | some z =>
      rw [hz] at h3
      obtain ⟨n, rfl⟩ := hgood M.k₁ z (List.mem_of_getElem? hz)
      simp only [Option.elim, E.enc_dec, Nat.add_right_cancel_iff] at h3
      rw [Fin.ext h3]
  exact ⟨y, hy, hlm, hacs, hrun⟩

/-- **Parsimony of the counting Cook–Levin formula.** Let $E$ be an encoding of a machine $M$ with
window depth $d$, let $x$ and $Y$ be lists of input symbols, let $\mathit{acc}$ be an output
symbol that is one of the effective symbols of $E$ for the output stack, and let
$m, T \in \mathbb{N}$ with $|x| \le m$. Put $H = m + (T + 1) d + 1$ and let $V$ be the number of
tableau variables of $E$ at bounds $T$ and $H$. Then the number of assignments
$\{0, \dots, V - 1\} \to \{\mathrm{true}, \mathrm{false}\}$ satisfying the counting
Cook–Levin formula for $x$, $Y$, $\mathit{acc}$, $m$ and $T$ equals the number of lists $y$ of
input symbols, all in $Y$, with $|x y| = m$, such that the idle-extended run of $M$ on $x y$ is
accepting for $\mathit{acc}$ after $T$ steps. -/
theorem satCount_phiC {x Ys : List (M.Γ M.k₀)} {acc : M.Γ M.k₁} {m T : ℕ} (hx : x.length ≤ m)
    (hacc : ∃ i, E.dec M.k₁ i = acc) :
    satCount (E.layout.numVars T (capH m T (depth M))) (phiC E x Ys acc m T) =
      (certSet x Ys acc m T).ncard := by
  set H := capH m T (depth M) with hHdef
  set V := E.layout.numVars T H with hV
  have hmH : m < H := by rw [hHdef]; unfold capH; omega
  have hof : ∀ s : List (M.Γ M.k₀),
      List.ofFn (fun p : Fin V => (E.runAsg s T H).getD p false) = E.runAsg s T H := by
    intro s
    apply List.ext_getElem
    · simp [E.runAsg_length, hV]
    · intro n h1 h2
      rw [List.getElem_ofFn]
      simp [List.getElem?_eq_getElem h2]
  unfold satCount
  symm
  refine Set.ncard_congr (fun y _ => fun p : Fin V => (E.runAsg (x ++ y) T H).getD p false)
    ?_ ?_ ?_
  · rintro y ⟨hy, hl, hA⟩
    change cnfSat _ (List.ofFn _)
    rw [hof]
    exact phiC_complete E hy hl hA
  · rintro y y' ⟨hy, hl, -⟩ ⟨hy', hl', -⟩ he
    have hra : E.runAsg (x ++ y) T H = E.runAsg (x ++ y') T H := by
      rw [← hof (x ++ y), ← hof (x ++ y')]
      exact congrArg List.ofFn he
    have hlit : ∀ p < V, E.RunLit (x ++ y) H p → E.RunLit (x ++ y') H p := by
      intro p hp hr
      by_contra hn
      have h1 := E.runAsg_get hp true (iff_of_true rfl hr)
      rw [hra, E.ra_false hp hn] at h1
      simp at h1
    have hcell : ∀ k < E.KK, ∀ j < H,
        E.cell (initList M (x ++ y)) k j = E.cell (initList M (x ++ y')) k j := by
      intro k hk j hj
      have hg := E.good_init (x ++ y)
      have hlt := E.cell_lt _ hg k j
      have h2 := hlit _ (E.cIdx_lt (Nat.zero_le T) hk hj hlt) (E.lit_cell0 (x ++ y) hk hj)
      exact (E.lit_c (x ++ y') (t := 0) hk hj hlt).1 h2
    have heq := E.row_inj H _ _ (E.good_init (x ++ y)) (E.good_init (x ++ y'))
      (fun k => (initList_height _ k).trans (by omega))
      (fun k => (initList_height _ k).trans (by omega)) rfl hcell
    have hst := congrArg (fun c => c.stk M.k₀) heq
    simp only [Enc.initList_k₀] at hst
    exact List.append_cancel_left hst
  · intro a ha
    obtain ⟨y, hy, hl, hA, hrun⟩ := phiC_sound E hx hacc (by rw [List.length_ofFn]) ha
    refine ⟨y, ⟨hy, hl, hA⟩, ?_⟩
    apply List.ofFn_injective
    exact (hof _).trans hrun.symm

end Count

end Cslib.Complexity.CountingCookLevin
