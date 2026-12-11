/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Extremal
import Mathlib.Topology.Order.IntermediateValue

/-!
# Structure of an extremal counterexample

Following Nikiforov (Trans. Amer. Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305), an
extremal configuration has a `0`-`1` matrix (`Extremal.zero_or_one`, Claim 2.4). If its graph is
not complete then: the edges have codegree less than the Lagrange multiplier (Claim 2.6), and the
complement is bipartite, with classes `U` and its complement such that every non-edge goes from a
vertex of `U` to a vertex outside `U` of smaller degree (`Extremal.structure_of_not_complete`,
Claims 2.5 and 2.7-2.9).

Each claim perturbs the weights on two or three vertices, possibly together with one symmetric
pair of entries, keeping the edge density; the changes of both densities are exact polynomials in
the perturbation. A perturbed minimizer with a zero weight contradicts the minimality of `n`
after deleting that vertex, which replaces Nikiforov's Claim 2.3.

In Claim 2.6 the codegree of the edge `ij` changes when weight moves along the non-edge `pq`,
unless `p` and `q` are joined to the same number of the vertices `i`, `j`. We therefore move the
weight along a non-edge with this property, which always exists: a non-edge at `i` or at `j` if
there is one, and any non-edge otherwise.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

variable {n : ℕ}

/-! ### Perturbations of the weights on three vertices -/

/-- The weight perturbation adding `a`, `b`, `c` at the vertices `i`, `j`, `k` (which need not be
distinct). -/
private noncomputable def pert (i j k : Fin n) (a b c : ℝ) : Fin n → ℝ :=
  fun v => (if v = i then a else 0) + (if v = j then b else 0) + (if v = k then c else 0)

private lemma sum_pert_mul (i j k : Fin n) (a b c : ℝ) (f : Fin n → ℝ) :
    ∑ v, pert i j k a b c v * f v = a * f i + b * f j + c * f k := by
  simp [pert, add_mul, Finset.sum_add_distrib]

private lemma sum_pert (i j k : Fin n) (a b c : ℝ) : ∑ v, pert i j k a b c v = a + b + c := by
  simpa using sum_pert_mul i j k a b c (fun _ => 1)

private lemma edgeDensity_pert {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    (i j k : Fin n) (a b c : ℝ) :
    edgeDensity A (pert i j k a b c) = 2 * (a * b * A i j + a * c * A i k + b * c * A j k) := by
  simp only [edgeDensity, pert, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hA.diag i, hA.diag j, hA.diag k, hA.symm j i, hA.symm k i, hA.symm k j]
  ring

private lemma triDegree_pert {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    (i j k : Fin n) (a b c : ℝ) (v : Fin n) :
    triDegree A (pert i j k a b c) v = 2 * (a * b * A i j * A v i * A v j +
      a * c * A i k * A v i * A v k + b * c * A j k * A v j * A v k) := by
  simp only [triDegree, pert, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hA.diag i, hA.diag j, hA.diag k, hA.symm j i, hA.symm k i, hA.symm k j]
  ring

private lemma sum_mul_triDegree_pert {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    (x : Fin n → ℝ) (i j k : Fin n) (a b c : ℝ) :
    ∑ v, x v * triDegree A (pert i j k a b c) v = 2 * (a * b * A i j * codegree A x i j +
      a * c * A i k * codegree A x i k + b * c * A j k * codegree A x j k) := by
  have : 2 * (a * b * A i j * codegree A x i j + a * c * A i k * codegree A x i k +
      b * c * A j k * codegree A x j k) = ∑ v, 2 * (a * b * A i j * (A i v * A j v * x v) +
      a * c * A i k * (A i v * A k v * x v) + b * c * A j k * (A j v * A k v * x v)) := by
    simp only [codegree, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [this]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [triDegree_pert hA, hA.symm v i, hA.symm v j, hA.symm v k]
  ring

private lemma triangleDensity_pert {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    (i j k : Fin n) (a b c : ℝ) :
    triangleDensity A (pert i j k a b c) = 6 * (a * b * c * A i j * A j k * A i k) := by
  simp only [triangleDensity, pert, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hA.diag i, hA.diag j, hA.diag k, hA.symm j i, hA.symm k i, hA.symm k j]
  ring

private lemma edgeDensity_add_pert {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    (x : Fin n → ℝ) (i j k : Fin n) (a b c : ℝ) :
    edgeDensity A (x + pert i j k a b c) = edgeDensity A x +
      2 * (a * degree A x i + b * degree A x j + c * degree A x k) +
      2 * (a * b * A i j + a * c * A i k + b * c * A j k) := by
  rw [edgeDensity_add hA.symm, sum_pert_mul, edgeDensity_pert hA]

private lemma triangleDensity_add_pert {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    (x : Fin n → ℝ) (i j k : Fin n) (a b c : ℝ) :
    triangleDensity A (x + pert i j k a b c) = triangleDensity A x +
      3 * (a * triDegree A x i + b * triDegree A x j + c * triDegree A x k) +
      6 * (a * b * A i j * codegree A x i j + a * c * A i k * codegree A x i k +
        b * c * A j k * codegree A x j k) + 6 * (a * b * c * A i j * A j k * A i k) := by
  rw [triangleDensity_add hA.symm, sum_pert_mul, sum_mul_triDegree_pert hA,
    triangleDensity_pert hA]
  ring

private lemma codegree_add_pert (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i j k : Fin n)
    (a b c : ℝ) (s t : Fin n) :
    codegree A (x + pert i j k a b c) s t = codegree A x s t +
      (a * A s i * A t i + b * A s j * A t j + c * A s k * A t k) := by
  have h := sum_pert_mul i j k a b c (fun v => A s v * A t v)
  simp only [codegree, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [show ∑ v, A s v * A t v * pert i j k a b c v = ∑ v, pert i j k a b c v * (A s v * A t v)
    from Finset.sum_congr rfl fun _ _ => mul_comm _ _, h]
  ring

private lemma add_pert_nonneg {x : Fin n → ℝ} (hx : ∀ v, 0 ≤ x v) {i j k : Fin n} {a b c : ℝ}
    (hi : 0 ≤ x i + pert i j k a b c i) (hj : 0 ≤ x j + pert i j k a b c j)
    (hk : 0 ≤ x k + pert i j k a b c k) (v : Fin n) : 0 ≤ x v + pert i j k a b c v := by
  by_cases hvi : v = i
  · subst hvi; exact hi
  by_cases hvj : v = j
  · subst hvj; exact hj
  by_cases hvk : v = k
  · subst hvk; exact hk
  simpa [pert, hvi, hvj, hvk] using hx v

private lemma IsProbVec.add_pert {x : Fin n → ℝ} (hx : IsProbVec x) {i j k : Fin n} {a b c : ℝ}
    (hs : a + b + c = 0) (hnn : ∀ v, 0 ≤ x v + pert i j k a b c v) :
    IsProbVec (x + pert i j k a b c) :=
  ⟨hnn, by simp [Finset.sum_add_distrib, hx.sum_eq_one, sum_pert, hs]⟩

/-! ### Counting zero and fractional entries after changing one pair -/

private lemma zeroCount_lt_setPair_zero {A : Fin n → Fin n → ℝ} {p q : Fin n} (hpq : p ≠ q)
    (h0 : A p q ≠ 0) : zeroCount A < zeroCount (setPair A p q 0) := by
  classical
  unfold zeroCount
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨(p, q), ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    refine ⟨hr.1, ?_⟩
    unfold setPair
    split_ifs <;> simp [hr.2]
  · simp [setPair, hpq]
  · simp [hpq, h0]

private lemma zeroCount_setPair_one {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    {p q : Fin n} (h0 : 0 < A p q) : zeroCount (setPair A p q 1) = zeroCount A := by
  classical
  unfold zeroCount
  congr 1
  apply Finset.filter_congr
  rintro ⟨r, s⟩ _
  simp only [setPair]
  split_ifs with hr
  · rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [h0.ne']
    · simp [hA.symm r s, h0.ne']
  · rfl

private lemma fracCount_setPair_one_lt {A : Fin n → Fin n → ℝ} {p q : Fin n} (h0 : 0 < A p q)
    (h1 : A p q < 1) : fracCount (setPair A p q 1) < fracCount A := by
  classical
  unfold fracCount
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨(p, q), ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    unfold setPair at hr
    split_ifs at hr
    · exact absurd hr.2 (lt_irrefl 1)
    · exact hr
  · simp [h0, h1]
  · intro hmem
    rw [Finset.mem_filter] at hmem
    have := hmem.2.2
    simp [setPair] at this

/-! ### Consequences of the extremality -/

private lemma Extremal.false_of_zero {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) {B : Fin n → Fin n → ℝ} {y : Fin n → ℝ} (hB : IsFractionalGraph B)
    (hy : IsProbVec y) (he : edgeDensity B y = e)
    (ht : triangleDensity B y ≤ triangleDensity A x) (v : Fin n) (hv : y v = 0) : False := by
  cases n with
  | zero => exact v.elim0
  | succ k =>
    have := h.minimal_n k (Nat.lt_succ_self k) _ _ (hB.succAbove v) (hy.succAbove hv)
    rw [edgeDensity_succAbove B hv, triangleDensity_succAbove B hv, he] at this
    linarith [h.lt]

/-- The weight perturbation moving `α` from `j` to `i`. -/
private lemma pert_two_apply (p q : Fin n) (α : ℝ) (v : Fin n) :
    pert p q p α (-α) 0 v = α * ((if v = p then 1 else 0) - (if v = q then 1 else 0)) := by
  simp only [pert]
  split_ifs <;> ring

/-- **Claim 2.4.** An extremal configuration has a `0`-`1` matrix. -/
theorem Extremal.zero_or_one {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) (i j : Fin n) : A i j = 0 ∨ A i j = 1 := by
  obtain ⟨hA, hx, he⟩ := h.feasible
  obtain ⟨l, m, hT, hc⟩ := h.lagrange
  by_contra hne
  rw [not_or] at hne
  have ha0 : 0 < A i j := lt_of_le_of_ne (hA.nonneg i j) (Ne.symm hne.1)
  have ha1 : A i j < 1 := lt_of_le_of_ne (hA.le_one i j) hne.2
  have hij : i ≠ j := by
    rintro rfl
    rw [hA.diag] at ha0
    exact lt_irrefl 0 ha0
  have hcl := hc i j ha0 ha1
  have hxi := h.pos i
  have hxj := h.pos j
  -- Moving `α` from `j` to `i` and setting the pair `ij` to `b`.
  have key : ∀ α b, 0 ≤ α → α ≤ x j → 0 ≤ b → b ≤ 1 →
      α * (degree A x i - degree A x j) - A i j * α ^ 2 +
        (b - A i j) * ((x i + α) * (x j - α)) = 0 →
      Feasible n e (setPair A i j b) (x + pert i j i α (-α) 0) ∧
      triangleDensity (setPair A i j b) (x + pert i j i α (-α) 0) = triangleDensity A x := by
    intro α b hα0 hα1 hb0 hb1 hE
    have hyi : (x + pert i j i α (-α) 0) i = x i + α := by simp [pert, hij]
    have hyj : (x + pert i j i α (-α) 0) j = x j - α := by
      simp [pert, hij.symm]
      ring
    refine ⟨⟨hA.setPair hij hb0 hb1, hx.add_pert (by ring) (add_pert_nonneg hx.nonneg ?_ ?_ ?_),
      ?_⟩, ?_⟩
    · simp [pert, hij]; linarith
    · simp [pert, hij.symm]; linarith
    · simp [pert, hij]; linarith
    · rw [edgeDensity_setPair hA hij, edgeDensity_add_pert hA, hyi, hyj, ← he, hA.diag i]
      linear_combination 2 * hE
    · rw [triangleDensity_setPair hA hij, codegree_add_pert, triangleDensity_add_pert hA, hyi,
        hyj, hT i, hT j, hcl, hA.diag i, hA.diag j]
      linear_combination (6 * l) * hE
  rcases lt_trichotomy (A i j * x j) (degree A x i - degree A x j) with hlt | heq | hgt
  · -- The pair entry reaches `0`: more zero entries.
    have hK : 0 < degree A x i - degree A x j + A i j * x i - A i j * x j := by
      nlinarith [mul_pos ha0 hxi]
    set α := A i j * x i * x j / (degree A x i - degree A x j + A i j * x i - A i j * x j)
      with hα
    have hαK : α * (degree A x i - degree A x j + A i j * x i - A i j * x j) =
        A i j * x i * x j := div_mul_cancel₀ _ hK.ne'
    have hα0 : 0 < α := by positivity
    have hαj : α < x j := by
      by_contra hc'
      rw [not_lt] at hc'
      have hK' : A i j * x i < degree A x i - degree A x j + A i j * x i - A i j * x j := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hc' hK.le, mul_lt_mul_of_pos_left hK' hxj]
    obtain ⟨hF, ht⟩ := key α 0 hα0.le hαj.le le_rfl zero_le_one (by linear_combination hαK)
    have h1 := h.maxZero _ _ hF ht
    have h2 := zeroCount_lt_setPair_zero (A := A) hij hne.1
    omega
  · -- The limit case: a minimizer with a zero weight.
    have hs : 0 < x i + x j := by linarith
    have hb0 : 0 ≤ A i j * x i / (x i + x j) := by positivity
    have hb1 : A i j * x i / (x i + x j) ≤ 1 := by
      rw [div_le_one hs]
      nlinarith [mul_lt_mul_of_pos_right ha1 hxi]
    obtain ⟨hF, ht⟩ := key (x j) _ hxj.le le_rfl hb0 hb1 (by rw [← heq]; ring)
    exact h.false_of_zero hF.1 hF.2.1 hF.2.2 ht.le j (by simp [pert, hij.symm])
  · -- The pair entry reaches `1`: fewer fractional entries.
    let g : ℝ → ℝ := fun α => α * (degree A x i - degree A x j) - A i j * α ^ 2 +
      (1 - A i j) * ((x i + α) * (x j - α))
    have hg : ContinuousOn g (Set.Icc 0 (x j)) := by
      apply Continuous.continuousOn
      fun_prop
    have h0 : (0 : ℝ) ∈ Set.Ioo (g (x j)) (g 0) := by
      constructor
      · simp only [g]
        nlinarith [mul_lt_mul_of_pos_left hgt hxj]
      · simp only [g]
        have : 0 < (1 - A i j) * (x i * x j) := by
          apply mul_pos <;> nlinarith
        nlinarith
    obtain ⟨α, ⟨hα0, hα1⟩, hgα⟩ := intermediate_value_Ioo' hxj.le hg h0
    obtain ⟨hF, ht⟩ := key α 1 hα0.le hα1.le zero_le_one le_rfl hgα
    have h1 := h.minFrac _ _ hF ht (zeroCount_setPair_one hA ha0)
    have h2 := fracCount_setPair_one_lt ha0 ha1
    omega

section Lagrange

variable {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} {l m : ℝ}

/-- **Claim 2.5.** The endpoints of a non-edge have different degrees. -/
private lemma Extremal.degree_ne (h : Extremal n e A x)
    (hT : ∀ v, triDegree A x v = 2 * l * degree A x v + m) {i j : Fin n} (hij : i ≠ j)
    (h0 : A i j = 0) : degree A x i ≠ degree A x j := by
  obtain ⟨hA, hx, he⟩ := h.feasible
  intro hd
  have hnn : ∀ v, 0 ≤ x v + pert i j i (-x i) (x i) 0 v := by
    refine add_pert_nonneg hx.nonneg ?_ ?_ ?_
    · simp [pert, hij]
    · simp [pert, hij.symm]; linarith [hx.nonneg i, hx.nonneg j]
    · simp [pert, hij]
  have hy := hx.add_pert (by ring) hnn
  refine h.false_of_zero hA hy ?_ ?_ i (by simp [pert, hij])
  · rw [edgeDensity_add_pert hA, ← he, h0, hd]
    ring
  · rw [triangleDensity_add_pert hA, hT i, hT j, h0, hd]
    apply le_of_eq
    ring

/-- Three pairwise non-adjacent vertices with increasing degrees contradict extremality. -/
private lemma Extremal.no_triangle_aux (h : Extremal n e A x)
    (hT : ∀ v, triDegree A x v = 2 * l * degree A x v + m) {u v w : Fin n} (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (h1 : A u v = 0) (h2 : A u w = 0) (h3 : A v w = 0)
    (hlt1 : degree A x u < degree A x v) (hlt2 : degree A x v < degree A x w) : False := by
  obtain ⟨hA, hx, he⟩ := h.feasible
  have hK : 0 < degree A x w - degree A x u := by linarith
  obtain ⟨r, hrK⟩ : ∃ r, r * (degree A x w - degree A x u) =
      x v * (degree A x w - degree A x v) := ⟨_, div_mul_cancel₀ _ hK.ne'⟩
  have hxv := hx.nonneg v
  have hr0 : 0 ≤ r := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hK]
  have hr1 : r ≤ x v := by
    by_contra hgt
    rw [not_le] at hgt
    nlinarith [mul_lt_mul_of_pos_right hgt hK]
  have hnn : ∀ t, 0 ≤ x t + pert u v w r (-x v) (x v - r) t := by
    refine add_pert_nonneg hx.nonneg ?_ ?_ ?_
    · simp [pert, huv, huw]; linarith [hx.nonneg u]
    · simp [pert, huv.symm, hvw]
    · simp [pert, huw.symm, hvw.symm]; linarith [hx.nonneg w]
  have hy := hx.add_pert (by ring) hnn
  refine h.false_of_zero hA hy ?_ ?_ v (by simp [pert, huv.symm, hvw])
  · rw [edgeDensity_add_pert hA, ← he, h1, h2, h3]
    linear_combination (-2) * hrK
  · rw [triangleDensity_add_pert hA, hT u, hT v, hT w, h1, h2, h3]
    apply le_of_eq
    linear_combination (-6 * l) * hrK

/-- **Claim 2.7.** The complement of the graph of an extremal configuration is triangle-free. -/
private lemma Extremal.no_triangle (h : Extremal n e A x)
    (hT : ∀ v, triDegree A x v = 2 * l * degree A x v + m) {u v w : Fin n} (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (h1 : A u v = 0) (h2 : A u w = 0) (h3 : A v w = 0) : False := by
  have hA := h.feasible.1
  have h1' : A v u = 0 := by rw [hA.symm]; exact h1
  have h2' : A w u = 0 := by rw [hA.symm]; exact h2
  have h3' : A w v = 0 := by rw [hA.symm]; exact h3
  have d1 := h.degree_ne hT huv h1
  have d2 := h.degree_ne hT huw h2
  have d3 := h.degree_ne hT hvw h3
  rcases lt_or_gt_of_ne d1 with a1 | a1 <;> rcases lt_or_gt_of_ne d2 with a2 | a2 <;>
    rcases lt_or_gt_of_ne d3 with a3 | a3
  · exact h.no_triangle_aux hT huv huw hvw h1 h2 h3 a1 a3
  · exact h.no_triangle_aux hT huw huv hvw.symm h2 h1 h3' a2 a3
  · exact absurd (a1.trans a3) (not_lt.2 a2.le)
  · exact h.no_triangle_aux hT huw.symm hvw.symm huv h2' h3' h1 a2 a1
  · exact h.no_triangle_aux hT huv.symm hvw huw h1' h3 h2 a1 a2
  · exact absurd (a3.trans a1) (not_lt.2 a2.le)
  · exact h.no_triangle_aux hT hvw huv.symm huw.symm h3 h1' h2' a3 a2
  · exact h.no_triangle_aux hT hvw.symm huw.symm huv.symm h3' h2' h1' a3 a1

private lemma codegree_comm (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    codegree A x i j = codegree A x j i := by
  simp only [codegree, mul_comm (A i _)]

/-- An edge `ij` and a vertex `k` adjacent to neither, with `degree j < degree k < degree i`,
contradict extremality when the codegree of `ij` is less than the Lagrange multiplier. -/
private lemma Extremal.edge_aux (h : Extremal n e A x)
    (hT : ∀ v, triDegree A x v = 2 * l * degree A x v + m) {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (h1 : A i j = 1) (hik : A i k = 0) (hjk : A j k = 0)
    (hc : codegree A x i j < l) (hlt1 : degree A x j < degree A x k)
    (hlt2 : degree A x k < degree A x i) : False := by
  obtain ⟨hA, hx, he⟩ := h.feasible
  have hP : 0 < degree A x i - degree A x k := by linarith
  have hR : 0 < degree A x k - degree A x j := by linarith
  have hxi := h.pos i
  have hxj := h.pos j
  set u := min (x i / (degree A x k - degree A x j)) (x j / (degree A x i - degree A x k))
    with hu
  have hu0 : 0 < u := lt_min (by positivity) (by positivity)
  have hui : u * (degree A x k - degree A x j) ≤ x i :=
    (le_div_iff₀ hR).mp (min_le_left _ _)
  have huj : u * (degree A x i - degree A x k) ≤ x j :=
    (le_div_iff₀ hP).mp (min_le_right _ _)
  set a := (degree A x k - degree A x j) * u with ha
  set b := (degree A x i - degree A x k) * u / (1 + u) with hb
  have hb1 : b * (1 + u) = (degree A x i - degree A x k) * u := div_mul_cancel₀ _ (by linarith)
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hbj : b ≤ x j := by nlinarith [mul_pos hb0 hu0]
  have hnn : ∀ v, 0 ≤ x v + pert i j k (-a) (-b) (a + b) v := by
    refine add_pert_nonneg hx.nonneg ?_ ?_ ?_
    · simp [pert, hij, hki.symm]; linarith
    · simp [pert, hij.symm, hkj.symm]; linarith
    · simp [pert, hki, hkj]; linarith [hx.nonneg k]
  have hy := hx.add_pert (by ring) hnn
  have hq : a * b = a * (degree A x i - degree A x k) + b * (degree A x j - degree A x k) := by
    rw [ha]
    linear_combination (degree A x k - degree A x j) * hb1
  have hmin := h.isMin _ _ ⟨hA, hy, by
    rw [edgeDensity_add_pert hA, ← he, h1, hik, hjk]
    linear_combination 2 * hq⟩
  rw [triangleDensity_add_pert hA, hT i, hT j, hT k, h1, hik, hjk] at hmin
  have : 0 < a * b * (l - codegree A x i j) := mul_pos (mul_pos ha0 hb0) (by linarith)
  have hq' : l * (a * b) = l * (a * (degree A x i - degree A x k) +
      b * (degree A x j - degree A x k)) := by rw [hq]
  nlinarith

/-- **Claim 2.8.** For an edge `ij` whose codegree is less than the Lagrange multiplier and a
vertex `k` adjacent to neither `i` nor `j`, the degrees of `i` and `j` lie on the same side of
the degree of `k`. -/
private lemma Extremal.edge_same_side (h : Extremal n e A x)
    (hT : ∀ v, triDegree A x v = 2 * l * degree A x v + m) {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (h1 : A i j = 1) (hik : A i k = 0) (hjk : A j k = 0)
    (hc : codegree A x i j < l) :
    0 < (degree A x i - degree A x k) * (degree A x j - degree A x k) := by
  have hA := h.feasible.1
  have d1 := h.degree_ne hT hki.symm hik
  have d2 := h.degree_ne hT hkj.symm hjk
  have h1' : A j i = 1 := by rw [hA.symm]; exact h1
  have hc' : codegree A x j i < l := by rw [codegree_comm]; exact hc
  rcases lt_or_gt_of_ne d1 with a1 | a1 <;> rcases lt_or_gt_of_ne d2 with a2 | a2
  · nlinarith
  · exact (h.edge_aux hT hij.symm hkj hki h1' hjk hik hc' a1 a2).elim
  · exact (h.edge_aux hT hij hki hkj h1 hik hjk hc a2 a1).elim
  · nlinarith

/-- A non-edge `pq` with `degree q < degree p` whose endpoints are joined to the same number of
endpoints of an edge `ij` shows that the codegree of `ij` is less than the Lagrange
multiplier. -/
private lemma Extremal.codegree_lt_aux (h : Extremal n e A x)
    (hT : ∀ v, triDegree A x v = 2 * l * degree A x v + m) {i j p q : Fin n} (hij : i ≠ j)
    (h1 : A i j = 1) (hpq : p ≠ q) (h0 : A p q = 0) (hprod : A i p * A j p = A i q * A j q)
    (hlt : degree A x q < degree A x p) : codegree A x i j < l := by
  obtain ⟨hA, hx, he⟩ := h.feasible
  by_contra hge
  rw [not_lt] at hge
  have hxq := h.pos q
  set ci : ℝ := (if i = p then 1 else 0) - (if i = q then 1 else 0) with hci
  set cj : ℝ := (if j = p then 1 else 0) - (if j = q then 1 else 0) with hcj
  have hyi : ∀ α, (x + pert p q p α (-α) 0) i = x i + α * ci := fun α => by
    rw [Pi.add_apply, pert_two_apply]
  have hyj : ∀ α, (x + pert p q p α (-α) 0) j = x j + α * cj := fun α => by
    rw [Pi.add_apply, pert_two_apply]
  -- Moving `α` from `q` to `p` and lowering the entry of `ij` to `b`.
  have key : ∀ α b, 0 ≤ α → α ≤ x q → 0 ≤ b → b ≤ 1 →
      α * (degree A x p - degree A x q) + (b - 1) * ((x i + α * ci) * (x j + α * cj)) = 0 →
      Feasible n e (setPair A i j b) (x + pert p q p α (-α) 0) ∧
      triangleDensity (setPair A i j b) (x + pert p q p α (-α) 0) = triangleDensity A x := by
    intro α b hα0 hα1 hb0 hb1 hE
    have hnn : ∀ v, 0 ≤ x v + pert p q p α (-α) 0 v := by
      refine add_pert_nonneg hx.nonneg ?_ ?_ ?_
      · simp [pert, hpq]; linarith [hx.nonneg p]
      · simp [pert, hpq.symm]; linarith
      · simp [pert, hpq]; linarith [hx.nonneg p]
    have hy := hx.add_pert (by ring) hnn
    have hF : Feasible n e (setPair A i j b) (x + pert p q p α (-α) 0) := ⟨hA.setPair hij hb0 hb1,
      hy, by
        rw [edgeDensity_setPair hA hij, edgeDensity_add_pert hA, hyi, hyj, ← he, h0, h1]
        linear_combination 2 * hE⟩
    refine ⟨hF, le_antisymm ?_ (h.isMin _ _ hF)⟩
    have hα : 0 ≤ α * (degree A x p - degree A x q) := mul_nonneg hα0 (by linarith)
    have : 0 ≤ α * (degree A x p - degree A x q) * (codegree A x i j - l) :=
      mul_nonneg hα (sub_nonneg.2 hge)
    suffices triangleDensity (setPair A i j b) (x + pert p q p α (-α) 0) = triangleDensity A x -
        6 * (α * (degree A x p - degree A x q) * (codegree A x i j - l)) by linarith
    rw [triangleDensity_setPair hA hij, codegree_add_pert, triangleDensity_add_pert hA, hyi, hyj,
      hT p, hT q, h0, h1]
    linear_combination (6 * codegree A x i j) * hE +
      (6 * (b - 1) * ((x i + α * ci) * (x j + α * cj)) * α) * hprod
  let g : ℝ → ℝ := fun α => (x i + α * ci) * (x j + α * cj) - α * (degree A x p - degree A x q)
  rcases le_or_gt (g (x q)) 0 with hg | hg
  · -- The entry of `ij` reaches `0`: more zero entries.
    have hgc : ContinuousOn g (Set.Icc 0 (x q)) := by
      apply Continuous.continuousOn
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (g (x q)) (g 0) := ⟨hg, by
      simp only [g]
      nlinarith [h.pos i, h.pos j]⟩
    obtain ⟨α, ⟨hα0, hα1⟩, hgα⟩ := intermediate_value_Icc' hxq.le hgc hmem
    obtain ⟨hF, ht⟩ := key α 0 hα0 hα1 le_rfl zero_le_one (by
      simp only [g] at hgα
      linear_combination -hgα)
    have h1' := h.maxZero _ _ hF ht
    have h2' := zeroCount_lt_setPair_zero (A := A) hij (by rw [h1]; exact one_ne_zero)
    omega
  · -- Otherwise the weight of `q` reaches `0`.
    have hD : 0 < x q * (degree A x p - degree A x q) :=
      mul_pos hxq (by linarith)
    set Y := (x i + x q * ci) * (x j + x q * cj) with hY
    have hY0 : x q * (degree A x p - degree A x q) < Y := by
      simp only [g] at hg
      linarith
    have hYpos : 0 < Y := hD.trans hY0
    have hb0 : 0 ≤ 1 - x q * (degree A x p - degree A x q) / Y := by
      rw [sub_nonneg, div_le_one hYpos]
      exact hY0.le
    have hb1 : 1 - x q * (degree A x p - degree A x q) / Y ≤ 1 := by
      have : 0 ≤ x q * (degree A x p - degree A x q) / Y := by positivity
      linarith
    obtain ⟨hF, ht⟩ := key (x q) _ hxq.le le_rfl hb0 hb1 (by
      rw [show 1 - x q * (degree A x p - degree A x q) / Y - 1 =
        -(x q * (degree A x p - degree A x q) / Y) by ring, neg_mul,
        div_mul_cancel₀ _ hYpos.ne']
      ring)
    exact h.false_of_zero hF.1 hF.2.1 hF.2.2 ht.le q (by simp [pert, hpq.symm])

/-- **Claim 2.6.** In an extremal configuration whose graph is not complete, every edge has
codegree less than the Lagrange multiplier. -/
private lemma Extremal.codegree_lt (h : Extremal n e A x)
    (hT : ∀ v, triDegree A x v = 2 * l * degree A x v + m) (hnc : ∃ p q, p ≠ q ∧ A p q = 0)
    {i j : Fin n} (hij : i ≠ j) (h1 : A i j = 1) : codegree A x i j < l := by
  have hA := h.feasible.1
  have hpair : ∃ u v, u ≠ v ∧ A u v = 0 ∧ A i u * A j u = A i v * A j v := by
    by_cases hI : ∃ w, w ≠ i ∧ A i w = 0
    · obtain ⟨w, hw, hw0⟩ := hI
      exact ⟨i, w, hw.symm, hw0, by simp [hA.diag, hw0]⟩
    by_cases hJ : ∃ w, w ≠ j ∧ A j w = 0
    · obtain ⟨w, hw, hw0⟩ := hJ
      exact ⟨j, w, hw.symm, hw0, by simp [hA.diag, hw0]⟩
    have hI' : ∀ w, w ≠ i → A i w = 1 := fun w hw =>
      (h.zero_or_one i w).resolve_left fun hw0 => hI ⟨w, hw, hw0⟩
    have hJ' : ∀ w, w ≠ j → A j w = 1 := fun w hw =>
      (h.zero_or_one j w).resolve_left fun hw0 => hJ ⟨w, hw, hw0⟩
    obtain ⟨u, v, huv, h0⟩ := hnc
    have hu1 : u ≠ i := by
      rintro rfl
      rw [hI' v huv.symm] at h0
      exact one_ne_zero h0
    have hu2 : u ≠ j := by
      rintro rfl
      rw [hJ' v huv.symm] at h0
      exact one_ne_zero h0
    have hv1 : v ≠ i := by
      rintro rfl
      rw [hA.symm, hI' u huv] at h0
      exact one_ne_zero h0
    have hv2 : v ≠ j := by
      rintro rfl
      rw [hA.symm, hJ' u huv] at h0
      exact one_ne_zero h0
    exact ⟨u, v, huv, h0, by rw [hI' u hu1, hJ' u hu2, hI' v hv1, hJ' v hv2]⟩
  obtain ⟨u, v, huv, h0, hprod⟩ := hpair
  rcases lt_or_gt_of_ne (h.degree_ne hT huv h0) with hlt | hlt
  · exact h.codegree_lt_aux hT hij h1 huv.symm (by rw [hA.symm]; exact h0) hprod.symm hlt
  · exact h.codegree_lt_aux hT hij h1 huv h0 hprod hlt

end Lagrange

/-- **Claims 2.5-2.9.** If the graph of an extremal configuration is not complete, its edges have
codegree less than the Lagrange multiplier and its complement is bipartite with classes `U` and
`Uᶜ`, every non-edge joining a vertex of `U` to a vertex of `Uᶜ` of smaller degree. -/
theorem Extremal.structure_of_not_complete {e : ℝ} {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (h : Extremal n e A x) (hnc : ∃ p q, p ≠ q ∧ A p q = 0) :
    ∃ l m : ℝ, (∀ i, triDegree A x i = 2 * l * degree A x i + m) ∧
      (∀ i j, i ≠ j → A i j = 1 → codegree A x i j < l) ∧
      ∃ U : Finset (Fin n), ∀ i j, i ≠ j → A i j = 0 →
        ((i ∈ U ↔ j ∉ U) ∧ (i ∈ U → degree A x j < degree A x i)) := by
  classical
  have hA := h.feasible.1
  obtain ⟨l, m, hT, -⟩ := h.lagrange
  have hcod : ∀ i j, i ≠ j → A i j = 1 → codegree A x i j < l := fun i j hij h1 =>
    h.codegree_lt hT hnc hij h1
  refine ⟨l, m, hT, hcod,
    Finset.univ.filter (fun u => ∃ v, v ≠ u ∧ A u v = 0 ∧ degree A x v < degree A x u), ?_⟩
  have key : ∀ i j, i ≠ j → A i j = 0 →
      (∃ v, v ≠ i ∧ A i v = 0 ∧ degree A x v < degree A x i) → degree A x j < degree A x i := by
    rintro i j hij h0 ⟨v, hvi, hv0, hvlt⟩
    rcases lt_or_gt_of_ne (h.degree_ne hT hij h0) with hlt | hgt
    · exfalso
      by_cases hvj : v = j
      · subst hvj
        linarith
      have hvj1 : A v j = 1 := (h.zero_or_one v j).resolve_left fun hvj0 =>
        h.no_triangle hT hvi.symm hij hvj hv0 h0 hvj0
      have := h.edge_same_side hT hvj hvi.symm hij hvj1
        (by rw [hA.symm]; exact hv0) (by rw [hA.symm]; exact h0) (hcod v j hvj hvj1)
      nlinarith
    · exact hgt
  intro i j hij h0
  have h0' : A j i = 0 := by rw [hA.symm]; exact h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, key i j hij h0⟩
  rcases lt_or_gt_of_ne (h.degree_ne hT hij h0) with hlt | hgt
  · exact ⟨fun hi => absurd (key i j hij h0 hi) (not_lt.2 hlt.le),
      fun hj => absurd ⟨i, hij, h0', hlt⟩ hj⟩
  · exact ⟨fun _ hj => absurd (key j i hij.symm h0' hj) (not_lt.2 hgt.le),
      fun _ => ⟨j, hij.symm, h0, hgt⟩⟩

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
