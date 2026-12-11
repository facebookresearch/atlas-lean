/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.CompleteGraph
public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Structure

/-!
# No extremal counterexample exists

Following Nikiforov (Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305), the graph
of an extremal configuration is complete: otherwise its complement contains an induced `4`-cycle
(Claim 2.10), which for triangles contradicts the second-order condition of Claim 2.11. A
complete extremal configuration contradicts Razborov's bound for weighted complete graphs
(`razborovTriangleDensity_le_triangleDensity_completeGraph`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

variable {n : ℕ}

private theorem codegree_comm' (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    codegree A x i j = codegree A x j i := by
  unfold codegree
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem edgeDensity_mul_weights (A : Fin n → Fin n → ℝ) (c : ℝ) (y : Fin n → ℝ) :
    edgeDensity A (fun a => c * y a) = c ^ 2 * edgeDensity A y := by
  unfold edgeDensity
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem triangleDensity_mul_weights (A : Fin n → Fin n → ℝ) (c : ℝ) (y : Fin n → ℝ) :
    triangleDensity A (fun a => c * y a) = c ^ 3 * triangleDensity A y := by
  unfold triangleDensity
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

private theorem sum_mul_triDegree_eq {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x Δ : Fin n → ℝ) :
    ∑ p, x p * triDegree A Δ p = ∑ q, ∑ r, A q r * Δ q * Δ r * codegree A x q r := by
  unfold triDegree codegree
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
  rw [hA p q, hA p r]
  ring

/-- Edge density of a join: `w` is adjacent to every other vertex. -/
private theorem edgeDensity_eq_of_forall_adj {A : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hsymm : ∀ i j, A i j = A j i) {w : Fin (n + 1)} (hww : A w w = 0)
    (hw : ∀ a, A w (w.succAbove a) = 1) {B : Fin n → Fin n → ℝ}
    (hB : ∀ a b, B a b = A (w.succAbove a) (w.succAbove b)) (x : Fin (n + 1) → ℝ)
    {y : Fin n → ℝ} (hy : ∀ a, y a = x (w.succAbove a)) :
    edgeDensity A x = 2 * x w * ∑ a, y a + edgeDensity B y := by
  have hw' : ∀ a, A (w.succAbove a) w = 1 := fun a => (hsymm _ _).trans (hw a)
  unfold edgeDensity
  simp only [Fin.sum_univ_succAbove _ w, hww, hw, hw', hB, hy, zero_mul, one_mul, zero_add,
    Finset.sum_add_distrib]
  have h1 : ∑ b, x w * x (w.succAbove b) = x w * ∑ a, x (w.succAbove a) :=
    (Finset.mul_sum ..).symm
  have h2 : ∑ a, x (w.succAbove a) * x w = x w * ∑ a, x (w.succAbove a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  linear_combination h1 + h2

/-- Triangle density of a join: `w` is adjacent to every other vertex. -/
private theorem triangleDensity_eq_of_forall_adj {A : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hsymm : ∀ i j, A i j = A j i) {w : Fin (n + 1)} (hww : A w w = 0)
    (hw : ∀ a, A w (w.succAbove a) = 1) {B : Fin n → Fin n → ℝ}
    (hB : ∀ a b, B a b = A (w.succAbove a) (w.succAbove b)) (x : Fin (n + 1) → ℝ)
    {y : Fin n → ℝ} (hy : ∀ a, y a = x (w.succAbove a)) :
    triangleDensity A x = 3 * x w * edgeDensity B y + triangleDensity B y := by
  have hw' : ∀ a, A (w.succAbove a) w = 1 := fun a => (hsymm _ _).trans (hw a)
  unfold triangleDensity edgeDensity
  simp only [Fin.sum_univ_succAbove _ w, hww, hw, hw', hB, hy, zero_mul, mul_zero, one_mul,
    mul_one, zero_add, Finset.sum_const_zero, Finset.sum_add_distrib]
  have h1 : ∑ b, ∑ c, A (w.succAbove b) (w.succAbove c) * x w * x (w.succAbove b) *
      x (w.succAbove c) = x w * ∑ a, ∑ b, A (w.succAbove a) (w.succAbove b) *
      x (w.succAbove a) * x (w.succAbove b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ a, ∑ c, A (w.succAbove a) (w.succAbove c) * x (w.succAbove a) * x w *
      x (w.succAbove c) = x w * ∑ a, ∑ b, A (w.succAbove a) (w.succAbove b) *
      x (w.succAbove a) * x (w.succAbove b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ a, ∑ b, A (w.succAbove a) (w.succAbove b) * x (w.succAbove a) *
      x (w.succAbove b) * x w = x w * ∑ a, ∑ b, A (w.succAbove a) (w.succAbove b) *
      x (w.succAbove a) * x (w.succAbove b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  linear_combination h1 + h2 + h3

private theorem adj_eq_one_of_mem_iff {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) {U : Finset (Fin n)}
    (hU : ∀ i j, i ≠ j → A i j = 0 →
      ((i ∈ U ↔ j ∉ U) ∧ (i ∈ U → degree A x j < degree A x i)))
    {a b : Fin n} (hab : a ≠ b) (hUab : a ∈ U ↔ b ∈ U) : A a b = 1 :=
  (h01 a b).resolve_left fun h0 => by have := (hU a b hab h0).1; tauto

private theorem exists_dominant {S T : Finset (Fin n)} (R : Fin n → Fin n → Prop)
    (hS : S.Nonempty)
    (hno : ∀ u ∈ S, ∀ v ∈ S, ∀ a ∈ T, ∀ b ∈ T, R u a → ¬ R v a → R v b → ¬ R u b → False) :
    ∃ u ∈ S, ∀ v ∈ S, ∀ a ∈ T, R v a → R u a := by
  classical
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image (fun v => (T.filter (R v)).card) hS
  refine ⟨u, hu, fun v hv a ha hva => ?_⟩
  by_contra hua
  have hsub : ¬ T.filter (R u) ⊆ T.filter (R v) := fun hsub => by
    have heq := Finset.eq_of_subset_of_card_le hsub (hmax v hv)
    have hav : a ∈ T.filter (R v) := Finset.mem_filter.2 ⟨ha, hva⟩
    rw [← heq] at hav
    exact hua (Finset.mem_filter.1 hav).2
  obtain ⟨b, hb, hb'⟩ := Finset.not_subset.1 hsub
  rw [Finset.mem_filter] at hb hb'
  exact hno v hv u hu a ha b hb.1 hva hua hb.2 fun hvb => hb' ⟨hb.1, hvb⟩

/-- A feasible configuration with a zero weight has larger triangle density. -/
private theorem Extremal.lt_of_eq_zero {e : ℝ} {A : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (h : Extremal n e A x) {B : Fin n → Fin n → ℝ} {y : Fin n → ℝ}
    (hB : IsFractionalGraph B) (hy : IsProbVec y) (hBy : edgeDensity B y = e) {p : Fin n}
    (hp : y p = 0) : triangleDensity A x < triangleDensity B y := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := p.isLt; omega⟩
  have hk := h.minimal_n k (Nat.lt_succ_self k) _ _ (hB.succAbove p) (hy.succAbove hp)
  rw [edgeDensity_succAbove B hp, triangleDensity_succAbove B hp, hBy] at hk
  exact h.lt.trans_le hk

private theorem Extremal.triangleDensity_pos {e : ℝ} {A : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (h : Extremal n e A x) : 0 < triangleDensity A x := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  have hlt := h.lt
  have hT0 := triangleDensity_nonneg hA hx
  have hG := edgeDensity_mul_le_triangleDensity hA hx
  rw [hE] at hG
  by_cases he : e ≤ 1 / 2
  · rw [razborovTriangleDensity_of_le_half he] at hlt
    linarith
  · rw [not_le] at he
    have : 0 < e * (2 * e - 1) := mul_pos (by linarith) (by linarith)
    linarith

/-- Adding a non-edge with no common neighbour contradicts minimality (Claim 2.10). -/
private theorem Extremal.false_of_codegree_eq_zero {e : ℝ} {A : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (h : Extremal n e A x) {p q : Fin n} (hpq : p ≠ q) (hApq : A p q = 0)
    (hcod : codegree A x p q = 0) : False := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  have hT := h.triangleDensity_pos
  have hB : IsFractionalGraph (setPair A p q 1) := hA.setPair hpq zero_le_one le_rfl
  have hEB : edgeDensity (setPair A p q 1) x = e + 2 * x p * x q := by
    rw [edgeDensity_setPair hA hpq, hApq, hE]
    ring
  have hTB : triangleDensity (setPair A p q 1) x = triangleDensity A x := by
    rw [triangleDensity_setPair hA hpq, hcod]
    ring
  have he0 : 0 ≤ e := hE ▸ edgeDensity_nonneg hA hx
  have hpos : 0 < 2 * x p * x q := mul_pos (mul_pos two_pos (h.pos p)) (h.pos q)
  have hE'pos : 0 < edgeDensity (setPair A p q 1) x := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = e / edgeDensity (setPair A p q 1) x := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := hα ▸ div_nonneg he0 hE'pos.le
  have hα1 : α < 1 := by
    rw [hα, div_lt_one hE'pos]
    linarith
  have hC := hB.smul hα0 hα1.le
  have hne := hE'pos.ne'
  have hfeas : Feasible n e (fun i j => α * setPair A p q 1 i j) x := by
    refine ⟨hC, hx, ?_⟩
    rw [edgeDensity_smul, hα]
    field_simp
  have hmin := h.isMin _ _ hfeas
  rw [triangleDensity_smul, hTB] at hmin
  have h3 : α ^ 3 < 1 := pow_lt_one₀ hα0 hα1 (by norm_num)
  nlinarith

/-- A vertex adjacent to all others contradicts minimality of `n` (Claim 2.10). -/
private theorem Extremal.false_of_forall_adj {e : ℝ} {A : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (h : Extremal n e A x) {w v : Fin n} (hvw : v ≠ w)
    (hw : ∀ u, u ≠ w → A w u = 1) : False := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := w.isLt; omega⟩
  have hwa : ∀ a, A w (w.succAbove a) = 1 := fun a => hw _ (Fin.succAbove_ne w a)
  obtain ⟨a0, rfl⟩ := Fin.exists_succAbove_eq hvw
  obtain ⟨m, hm_def⟩ : ∃ m, m = ∑ a, x (w.succAbove a) := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hm_def]
    exact lt_of_lt_of_le (h.pos _) (Finset.single_le_sum (f := fun a => x (w.succAbove a))
      (fun a _ => (h.pos _).le) (Finset.mem_univ a0))
  have hsum : x w + m = 1 := by
    rw [hm_def, ← Fin.sum_univ_succAbove x w]
    exact hx.sum_eq_one
  obtain ⟨y, hy⟩ : ∃ y : Fin k → ℝ, ∀ a, y a = x (w.succAbove a) / m :=
    ⟨fun a => x (w.succAbove a) / m, fun _ => rfl⟩
  have hyP : IsProbVec y := by
    refine ⟨fun a => by rw [hy]; exact div_nonneg (h.pos _).le hm.le, ?_⟩
    simp only [hy, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← hm_def, mul_inv_cancel₀ hm.ne']
  have hxy : ∀ a, m * y a = x (w.succAbove a) := fun a => by
    rw [hy]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : Fin k → Fin k → ℝ, ∀ a b, B a b = A (w.succAbove a) (w.succAbove b) :=
    ⟨_, fun _ _ => rfl⟩
  have hBf : IsFractionalGraph B := by
    have hs := hA.succAbove w
    exact ⟨fun a => by rw [hB]; exact hs.diag a, fun a b => by rw [hB, hB]; exact hs.symm a b,
      fun a b => by rw [hB]; exact hs.nonneg a b, fun a b => by rw [hB]; exact hs.le_one a b⟩
  have hEA : edgeDensity A x = 2 * x w * m + m ^ 2 * edgeDensity B y := by
    rw [edgeDensity_eq_of_forall_adj hA.symm (hA.diag w) hwa hB x (y := fun a => m * y a) hxy,
      edgeDensity_mul_weights, ← Finset.mul_sum, hyP.sum_eq_one]
    ring
  have hTA : triangleDensity A x =
      3 * x w * (m ^ 2 * edgeDensity B y) + m ^ 3 * triangleDensity B y := by
    rw [triangleDensity_eq_of_forall_adj hA.symm (hA.diag w) hwa hB x (y := fun a => m * y a)
      hxy, edgeDensity_mul_weights, triangleDensity_mul_weights]
  have hmin := h.minimal_n k (Nat.lt_succ_self k) B y hBf hyP
  obtain ⟨s, u, v', hv', hvu, hsu, hEz⟩ :=
    exists_profile (edgeDensity_nonneg hBf hyP) (edgeDensity_lt_one hBf hyP)
  obtain ⟨z, hzP, hEz', hTz'⟩ : ∃ z : Fin (s + 1) → ℝ, IsProbVec z ∧
      edgeDensity completeGraph z = edgeDensity B y ∧
      triangleDensity completeGraph z = razborovTriangleDensity (edgeDensity B y) :=
    ⟨profile s u v', isProbVec_profile (hv'.le.trans hvu) hv'.le hsu, hEz,
      by rw [triangleDensity_profile_eq hv' hvu hsu, hEz]⟩
  obtain ⟨z', hz0, hzs⟩ : ∃ z' : Fin (s + 1 + 1) → ℝ, z' 0 = x w ∧ ∀ a, z' a.succ = m * z a :=
    ⟨Fin.cons (x w) fun a => m * z a, Fin.cons_zero _ _, fun a => Fin.cons_succ _ _ _⟩
  have hz'P : IsProbVec z' := by
    refine ⟨fun i => ?_, ?_⟩
    · induction i using Fin.cases with
      | zero => rw [hz0]; exact (h.pos w).le
      | succ a => rw [hzs]; exact mul_nonneg hm.le (hzP.nonneg a)
    · rw [Fin.sum_univ_succ, hz0]
      simp only [hzs]
      rw [← Finset.mul_sum, hzP.sum_eq_one]
      linarith
  have hK0 : ∀ a, completeGraph (0 : Fin (s + 1 + 1)) ((0 : Fin (s + 1 + 1)).succAbove a) = 1 :=
    fun a => by
      rw [Fin.succAbove_zero]
      unfold completeGraph
      simp [(Fin.succ_ne_zero a).symm]
  have hKB : ∀ a b : Fin (s + 1), completeGraph a b =
      completeGraph ((0 : Fin (s + 1 + 1)).succAbove a) ((0 : Fin (s + 1 + 1)).succAbove b) :=
    fun a b => by
      rw [Fin.succAbove_zero]
      unfold completeGraph
      simp only [Fin.succ_inj]
  have hzy : ∀ a, m * z a = z' ((0 : Fin (s + 1 + 1)).succAbove a) := fun a => by
    rw [Fin.succAbove_zero, hzs]
  have hK00 : completeGraph (0 : Fin (s + 1 + 1)) 0 = 0 := by simp [completeGraph]
  have hEK : edgeDensity completeGraph z' = e := by
    rw [edgeDensity_eq_of_forall_adj isFractionalGraph_completeGraph.symm hK00 hK0 hKB z'
      (y := fun a => m * z a) hzy, edgeDensity_mul_weights, hEz', ← Finset.mul_sum,
      hzP.sum_eq_one, hz0, ← hE, hEA]
    ring
  have hTK : triangleDensity completeGraph z' ≤ triangleDensity A x := by
    rw [triangleDensity_eq_of_forall_adj isFractionalGraph_completeGraph.symm hK00 hK0 hKB z'
      (y := fun a => m * z a) hzy, edgeDensity_mul_weights, triangleDensity_mul_weights, hEz',
      hTz', hz0, hTA]
    have := mul_le_mul_of_nonneg_left hmin (pow_nonneg hm.le 3)
    linarith
  have hb := razborovTriangleDensity_le_triangleDensity_completeGraph hz'P
  rw [hEK] at hb
  linarith [h.lt]

/-- **Claim 2.11** for triangles: an extremal configuration has no induced `4`-cycle. -/
private theorem Extremal.false_of_inducedCycle {e : ℝ} {A : Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (h : Extremal n e A x) {lam mu : ℝ}
    (hlag : ∀ i, triDegree A x i = 2 * lam * degree A x i + mu)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) {U : Finset (Fin n)}
    (hU : ∀ i j, i ≠ j → A i j = 0 →
      ((i ∈ U ↔ j ∉ U) ∧ (i ∈ U → degree A x j < degree A x i)))
    {i j k l : Fin n} (hi : i ∈ U) (hj : j ∈ U) (hk : k ∉ U) (hl : l ∉ U)
    (hik : A i k = 0) (hjl : A j l = 0) (hjk : A j k = 1) (hil : A i l = 1) : False := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  have hij : i ≠ j := by
    rintro rfl
    rw [hjl] at hil
    exact zero_ne_one hil
  have hkl : k ≠ l := by
    rintro rfl
    rw [hjl] at hjk
    exact zero_ne_one hjk
  have hik' : i ≠ k := by rintro rfl; exact hk hi
  have hil' : i ≠ l := by rintro rfl; exact hl hi
  have hjk' : j ≠ k := by rintro rfl; exact hk hj
  have hjl' : j ≠ l := by rintro rfl; exact hl hj
  have hijA : A i j = 1 := adj_eq_one_of_mem_iff h01 hU hij (iff_of_true hi hj)
  have hklA : A k l = 1 := adj_eq_one_of_mem_iff h01 hU hkl (iff_of_false hk hl)
  have hki : A k i = 0 := by rw [hA.symm]; exact hik
  have hlj : A l j = 0 := by rw [hA.symm]; exact hjl
  have hji : A j i = 1 := by rw [hA.symm]; exact hijA
  have hkj : A k j = 1 := by rw [hA.symm]; exact hjk
  have hli : A l i = 1 := by rw [hA.symm]; exact hil
  have hlk : A l k = 1 := by rw [hA.symm]; exact hklA
  have hii := hA.diag i
  have hjj := hA.diag j
  have hkk := hA.diag k
  have hll := hA.diag l
  obtain ⟨ca, hca_def, hca⟩ : ∃ c, c = degree A x i - degree A x k ∧ 0 < c :=
    ⟨_, rfl, sub_pos.2 ((hU i k hik' hik).2 hi)⟩
  obtain ⟨cb, hcb_def, hcb⟩ : ∃ c, c = degree A x j - degree A x l ∧ 0 < c :=
    ⟨_, rfl, sub_pos.2 ((hU j l hjl' hjl).2 hj)⟩
  obtain ⟨t, ht_def⟩ : ∃ t, t = min (x j / ca) (x k / cb) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht_def]
    exact le_min (div_nonneg (hx.nonneg j) hca.le) (div_nonneg (hx.nonneg k) hcb.le)
  have htj : t * ca ≤ x j := (le_div_iff₀ hca).1 (by rw [ht_def]; exact min_le_left _ _)
  have htk : t * cb ≤ x k := (le_div_iff₀ hcb).1 (by rw [ht_def]; exact min_le_right _ _)
  obtain ⟨α, hα⟩ : ∃ α, α = t * cb := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -(t * ca) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; exact mul_nonneg ht0 hcb.le
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : Fin n → ℝ, ∀ p, Δ p = (if p = i then α else 0) +
      (if p = j then β else 0) - (if p = k then α else 0) - (if p = l then β else 0) :=
    ⟨_, fun _ => rfl⟩
  have hΔ : ∀ f : Fin n → ℝ, ∑ p, f p * Δ p = α * (f i - f k) + β * (f j - f l) := by
    intro f
    simp only [hΔdef, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hΔ' : ∀ f : Fin n → ℝ, ∑ p, Δ p * f p = α * (f i - f k) + β * (f j - f l) := fun f => by
    rw [← hΔ f]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hΔi : Δ i = α := by rw [hΔdef]; simp [hij, hik', hil']
  have hΔj : Δ j = β := by rw [hΔdef]; simp [hij.symm, hjk', hjl']
  have hΔk : Δ k = -α := by rw [hΔdef]; simp [hik'.symm, hjk'.symm, hkl]
  have hΔl : Δ l = -β := by rw [hΔdef]; simp [hil'.symm, hjl'.symm, hkl.symm]
  have hΔo : ∀ p, p ≠ i → p ≠ j → p ≠ k → p ≠ l → Δ p = 0 := fun p h1 h2 h3 h4 => by
    rw [hΔdef]
    simp [h1, h2, h3, h4]
  have hy : IsProbVec (x + Δ) := by
    refine ⟨fun p => ?_, ?_⟩
    · rw [Pi.add_apply]
      by_cases h1 : p = i
      · rw [h1, hΔi]; linarith [hx.nonneg i]
      by_cases h2 : p = j
      · rw [h2, hΔj, hβ]; linarith
      by_cases h3 : p = k
      · rw [h3, hΔk, hα]; linarith
      by_cases h4 : p = l
      · rw [h4, hΔl, hβ]; linarith [hx.nonneg l, mul_nonneg ht0 hca.le]
      rw [hΔo p h1 h2 h3 h4, add_zero]
      exact hx.nonneg p
    · simp only [Pi.add_apply]
      rw [Finset.sum_add_distrib, hx.sum_eq_one]
      have h1 := hΔ (fun _ => 1)
      simp only [one_mul, sub_self, mul_zero, add_zero] at h1
      rw [h1, add_zero]
  have hcane := hca.ne'
  have hcbne := hcb.ne'
  have hzero : ∃ p, (x + Δ) p = 0 := by
    rcases min_choice (x j / ca) (x k / cb) with hmin | hmin
    · refine ⟨j, ?_⟩
      have : x j / ca * ca = x j := by field_simp
      rw [Pi.add_apply, hΔj, hβ, ht_def, hmin]
      linarith
    · refine ⟨k, ?_⟩
      have : x k / cb * cb = x k := by field_simp
      rw [Pi.add_apply, hΔk, hα, ht_def, hmin]
      linarith
  have hEΔ : edgeDensity A Δ = 0 := by
    unfold edgeDensity
    have h1 : ∀ q, ∑ r, A q r * Δ q * Δ r =
        Δ q * (α * (A q i - A q k) + β * (A q j - A q l)) := by
      intro q
      rw [hΔ (fun r => A q r * Δ q)]
      ring
    simp only [h1]
    rw [hΔ' (fun q => α * (A q i - A q k) + β * (A q j - A q l))]
    simp only [hii, hik, hijA, hil, hki, hkk, hkj, hklA, hji, hjk, hjj, hjl, hli, hlk, hlj, hll]
    ring
  have hEy : edgeDensity A (x + Δ) = e := by
    rw [edgeDensity_add hA.symm, hEΔ, hΔ' (degree A x), hE, hα, hβ, hca_def, hcb_def]
    ring
  have hS1 : ∑ p, Δ p * triDegree A x p = 0 := by
    rw [hΔ' (triDegree A x), hlag i, hlag k, hlag j, hlag l, hα, hβ, hca_def, hcb_def]
    ring
  have hS2 : ∑ p, x p * triDegree A Δ p = 2 * α * β * (codegree A x i j + codegree A x k l -
      codegree A x j k - codegree A x i l) := by
    rw [sum_mul_triDegree_eq hA.symm]
    have h1 : ∀ q, ∑ r, A q r * Δ q * Δ r * codegree A x q r =
        Δ q * (α * (A q i * codegree A x q i - A q k * codegree A x q k) +
          β * (A q j * codegree A x q j - A q l * codegree A x q l)) := by
      intro q
      have h2 := hΔ (fun r => A q r * Δ q * codegree A x q r)
      rw [show ∑ r, A q r * Δ q * Δ r * codegree A x q r =
        ∑ r, A q r * Δ q * codegree A x q r * Δ r from
          Finset.sum_congr rfl fun r _ => by ring, h2]
      ring
    simp only [h1]
    rw [hΔ' (fun q => α * (A q i * codegree A x q i - A q k * codegree A x q k) +
      β * (A q j * codegree A x q j - A q l * codegree A x q l))]
    simp only [hii, hik, hijA, hil, hki, hkk, hkj, hklA, hji, hjk, hjj, hjl, hli, hlk, hlj, hll]
    rw [codegree_comm' A x j i, codegree_comm' A x k j, codegree_comm' A x l i,
      codegree_comm' A x l k]
    ring
  have hcase : ∀ p, Δ p = 0 ∨ p = i ∨ p = j ∨ p = k ∨ p = l := by
    intro p
    by_cases h1 : p = i
    · exact Or.inr (Or.inl h1)
    by_cases h2 : p = j
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : p = k
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : p = l
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    exact Or.inl (hΔo p h1 h2 h3 h4)
  have htf : ∀ p q r, (p = i ∨ p = j ∨ p = k ∨ p = l) → (q = i ∨ q = j ∨ q = k ∨ q = l) →
      (r = i ∨ r = j ∨ r = k ∨ r = l) → A p q * A q r * A p r = 0 := by
    intro p q r hp hq hr
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl <;> simp [hik, hki, hjl, hlj, hA.diag]
  have hS3 : triangleDensity A Δ = 0 := by
    unfold triangleDensity
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun r _ => ?_
    by_cases hp : Δ p = 0
    · rw [hp]; ring
    by_cases hq : Δ q = 0
    · rw [hq]; ring
    by_cases hr : Δ r = 0
    · rw [hr]; ring
    rw [htf p q r ((hcase p).resolve_left hp) ((hcase q).resolve_left hq)
      ((hcase r).resolve_left hr)]
    ring
  have hTy : triangleDensity A (x + Δ) = triangleDensity A x + 6 * (α * β) *
      (codegree A x i j + codegree A x k l - codegree A x j k - codegree A x i l) := by
    rw [triangleDensity_add hA.symm, hS1, hS2, hS3]
    ring
  have hsame : ∀ a b, a ≠ b → (a ∈ U ↔ b ∈ U) → A a b = 1 :=
    fun a b hab hUab => adj_eq_one_of_mem_iff h01 hU hab hUab
  have hS : 0 ≤ codegree A x i j + codegree A x k l - codegree A x j k - codegree A x i l := by
    have hrw : codegree A x i j + codegree A x k l - codegree A x j k - codegree A x i l =
        ∑ p, x p * ((A i p - A k p) * (A j p - A l p)) := by
      unfold codegree
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hrw]
    refine Finset.sum_nonneg fun p _ => mul_nonneg (hx.nonneg p) ?_
    by_cases hpU : p ∈ U
    · by_cases hpi : p = i
      · rw [hpi, hii, hki]; simp
      by_cases hpj : p = j
      · rw [hpj, hijA, hkj]; simp
      rw [hsame i p (Ne.symm hpi) (iff_of_true hi hpU), hsame j p (Ne.symm hpj)
        (iff_of_true hj hpU)]
      exact mul_nonneg (sub_nonneg.2 (hA.le_one k p)) (sub_nonneg.2 (hA.le_one l p))
    · by_cases hpk : p = k
      · rw [hpk, hik, hkk]; simp
      by_cases hpl : p = l
      · rw [hpl, hil, hklA]; simp
      rw [hsame k p (Ne.symm hpk) (iff_of_false hk hpU), hsame l p (Ne.symm hpl)
        (iff_of_false hl hpU)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hA.le_one i p))
        (sub_nonpos.2 (hA.le_one j p))
  have hαβ : α * β ≤ 0 := by
    rw [hα, hβ]
    nlinarith [mul_nonneg (mul_nonneg ht0 hcb.le) (mul_nonneg ht0 hca.le)]
  obtain ⟨p, hp⟩ := hzero
  have hlt := h.lt_of_eq_zero hA hy hEy hp
  rw [hTy] at hlt
  nlinarith

/-- **No extremal counterexample.** -/
theorem Extremal.false {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) : False := by
  obtain ⟨hA, hx, hE⟩ := h.feasible
  have h01 := h.zero_or_one
  by_cases hnc : ∃ p q, p ≠ q ∧ A p q = 0
  · obtain ⟨lam, mu, hlag, -, U, hU⟩ := h.structure_of_not_complete hnc
    obtain ⟨p0, q0, hpq0, hA0⟩ := hnc
    have hsame : ∀ a b, a ≠ b → (a ∈ U ↔ b ∈ U) → A a b = 1 :=
      fun a b hab hUab => adj_eq_one_of_mem_iff h01 hU hab hUab
    have hC4 : ∀ i j k l, i ∈ U → j ∈ U → k ∉ U → l ∉ U → A i k = 0 → A j l = 0 →
        A j k = 1 → A i l = 1 → False :=
      fun i j k l hi hj hk hl hik hjl hjk hil =>
        h.false_of_inducedCycle hlag h01 hU hi hj hk hl hik hjl hjk hil
    obtain ⟨a0, ha0, b0, hb0⟩ : ∃ a ∈ U, ∃ b, b ∉ U := by
      by_cases hp : p0 ∈ U
      · exact ⟨p0, hp, q0, (hU p0 q0 hpq0 hA0).1.1 hp⟩
      · refine ⟨q0, ?_, p0, hp⟩
        by_contra hq
        exact hp ((hU p0 q0 hpq0 hA0).1.2 hq)
    obtain ⟨u1, hu1, hd1⟩ := exists_dominant (S := U) (T := Uᶜ) (fun a b => A a b = 1)
      ⟨a0, ha0⟩ fun u hu v hv a ha b hb hua hva hvb hub => by
        rw [Finset.mem_compl] at ha hb
        exact hC4 v u a b hv hu ha hb ((h01 v a).resolve_right hva)
          ((h01 u b).resolve_right hub) hua hvb
    obtain ⟨u2, hu2, hd2⟩ := exists_dominant (S := Uᶜ) (T := U) (fun a b => A a b = 1)
      ⟨b0, Finset.mem_compl.2 hb0⟩ fun u hu v hv a ha b hb hua hva hvb hub => by
        rw [Finset.mem_compl] at hu hv
        exact hC4 a b v u ha hb hv hu
          (by rw [hA.symm a v]; exact (h01 v a).resolve_right hva)
          (by rw [hA.symm b u]; exact (h01 u b).resolve_right hub)
          (by rw [hA.symm b v]; exact hvb) (by rw [hA.symm a u]; exact hua)
    rw [Finset.mem_compl] at hu2
    by_cases hc1 : ∀ a, a ∉ U → A u1 a = 1
    · refine h.false_of_forall_adj (w := u1) (v := b0) (by rintro rfl; exact hb0 hu1)
        fun v hv => ?_
      by_cases hvU : v ∈ U
      · exact hsame u1 v (Ne.symm hv) (iff_of_true hu1 hvU)
      · exact hc1 v hvU
    by_cases hc2 : ∀ a, a ∈ U → A u2 a = 1
    · refine h.false_of_forall_adj (w := u2) (v := a0) (by rintro rfl; exact hu2 ha0)
        fun v hv => ?_
      by_cases hvU : v ∈ U
      · exact hc2 v hvU
      · exact hsame u2 v (Ne.symm hv) (iff_of_false hu2 hvU)
    push Not at hc1 hc2
    obtain ⟨x0, hx0U, hx0⟩ := hc1
    obtain ⟨y0, hy0U, hy0⟩ := hc2
    have hxU : ∀ v ∈ U, A v x0 = 0 := fun v hv =>
      (h01 v x0).resolve_right fun h1 => hx0 (hd1 v hv x0 (Finset.mem_compl.2 hx0U) h1)
    have hyU : ∀ v, v ∉ U → A v y0 = 0 := fun v hv =>
      (h01 v y0).resolve_right fun h1 => hy0 (hd2 v (Finset.mem_compl.2 hv) y0 hy0U h1)
    refine h.false_of_codegree_eq_zero (p := x0) (q := y0) (by rintro rfl; exact hx0U hy0U)
      (by rw [hA.symm]; exact hxU y0 hy0U) ?_
    unfold codegree
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hpU : p ∈ U
    · rw [hA.symm x0 p, hxU p hpU]; ring
    · rw [hA.symm y0 p, hyU p hpU]; ring
  · have hK : A = completeGraph := by
      funext p q
      unfold completeGraph
      split_ifs with hpq
      · rw [hpq]; exact hA.diag q
      · exact (h01 p q).resolve_left fun h0 => hnc ⟨p, q, hpq, h0⟩
    have hb := razborovTriangleDensity_le_triangleDensity_completeGraph hx
    rw [← hK, hE] at hb
    exact absurd h.lt (not_lt.2 hb)

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
