/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Basic

@[expose] public section

/-!
# Reductions of the sequential-versus-anonymous program

Jin, Lu, Tang and Xiao, *Tight revenue gaps among simple mechanisms*, §3.1 and Appendices B,
C.3. We work with finite lists of triangular parameters `(v, q)`. Revenues in this file are
values of the list formula `seqRevenueList` (`seqRevenue` in `Basic.lean`); that this formula is
the expected receipt of the library mechanism `sequentialPostedPrice` is a separate theorem,
`sequentialPostedPriceRevenue_eq_seqRevenue`, of a later companion module on the library
benchmarks.

* `toTri`: a regular environment, a duplicate-free order and nonnegative prices give
  triangular parameters with the same value of the revenue formula and, at every nonnegative
  common price, anonymous revenue no larger (Lemma 2). The source uses the full optimal order;
  a duplicate-free sublist is an extension.
* `seqRevenueList_le_insertionSort`: visiting buyers in decreasing order of `v` gives the
  largest value of the formula (Lemma 1, ordering part, by an exchange argument).
* `exists_equalRevenue_reduction`: the reduction of Lemma 11, which splits off one unit of the
  formula against the source's limiting triangular law `TRI(∞)` in the anonymous constraint.
  `TRI(∞)` is the limit of `TRI(N, 1/N)` as `N → ∞`, with CDF `x ↦ x / (1 + x)` for `x ≥ 0`
  and `0` below.
  It is not the classical equal-revenue (Pareto) law with CDF `1 - 1/x` on `[1, ∞)`: it earns
  `p / (p + 1) < 1` at every finite nonnegative price `p` (a negative price is accepted and
  paid), so its unit is the supremum over nonnegative prices.
* `seqRevenueList_le_one_add_excess`: the deterministic value `1` that makes the objective
  `1 + ∑ (vᵢ - 1) qᵢ ∏_{j<i} (1 - qⱼ)`.
-/

open MeasureTheory Set Filter

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

/-- The product of the formulas `triRefuse v q x` over the list. For parameters `v ≥ 0`,
`0 ≤ q ≤ 1` (`Valid`, as in Jin, Lu, Tang and Xiao, §2.1) it is the probability that
independent triangular buyers all refuse the price `x`; for the empty list it is `1` at every
price. The source (§3.1) writes this product at nonnegative prices `x` over the buyers with
`v ≥ x` only; for `x > 0` the other factors are `1`. -/
noncomputable def triProd (L : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (L.map fun a => triRefuse a.1 a.2 x).prod

/-- The anonymous revenue formula `x (1 - triProd L x)`. For a `Valid` list it is the expected
revenue of the common price `x` against independent triangular buyers; for general real pairs it
need not be: `triAP [(1, 2)] 1 = 2`. Jin, Lu, Tang and Xiao (§2.2, §3.1) take independent
triangular buyers with `v ≥ 0`, `0 ≤ q ≤ 1` and a nonnegative common price. At a negative price
`x` a nonempty `Valid` list gives `x`, every buyer accepting, and the empty list gives `0`, since
no buyer pays. -/
noncomputable def triAP (L : List (ℝ × ℝ)) (x : ℝ) : ℝ := x * (1 - triProd L x)

/-- Parameters `v ≥ 0` and `q ∈ [0, 1]`, those of the triangular laws `TRI(v, q)` of Jin, Lu,
Tang and Xiao (§2.1). It does not restrict prices; the source's common prices are nonnegative. -/
def Valid (L : List (ℝ × ℝ)) : Prop := ∀ a ∈ L, 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ 1

/-- `∑ vᵢ qᵢ`. -/
noncomputable def sumVQ (L : List (ℝ × ℝ)) : ℝ := (L.map fun a => a.1 * a.2).sum

/-- `∏ (1 - qᵢ)`. -/
noncomputable def survProd (L : List (ℝ × ℝ)) : ℝ := (L.map fun a => 1 - a.2).prod

/-- The excess objective `∑ (vᵢ - 1) qᵢ ∏_{j<i} (1 - qⱼ)`. -/
noncomputable def excess : List (ℝ × ℝ) → ℝ
  | [] => 0
  | a :: l => (a.1 - 1) * a.2 + (1 - a.2) * excess l

/-- The order "the first coordinate does not increase". -/
def GeFst (a b : ℝ × ℝ) : Prop := b.1 ≤ a.1

noncomputable instance : DecidableRel GeFst := fun a b => inferInstanceAs (Decidable (b.1 ≤ a.1))

instance : Std.Total GeFst := ⟨fun a b => le_total b.1 a.1⟩

instance : IsTrans (ℝ × ℝ) GeFst := ⟨fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩

section Lists

lemma Valid.cons {a : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : Valid (a :: l)) :
    (0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ 1) ∧ Valid l :=
  ⟨h a (List.mem_cons_self ..), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

lemma Valid.of_subset {l l' : List (ℝ × ℝ)} (h : Valid l) (hs : ∀ a ∈ l', a ∈ l) : Valid l' :=
  fun a ha => h a (hs a ha)

lemma triRefuse_nonneg {v q p : ℝ} (_hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ triRefuse v q p := by
  unfold triRefuse
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · push Not at h1
    apply div_nonneg <;> nlinarith

lemma triRefuse_le_one {v q p : ℝ} (hv : 0 ≤ v) (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    triRefuse v q p ≤ 1 := by
  unfold triRefuse
  split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · push Not at h1
    rcases eq_or_lt_of_le (mul_nonneg hv hq0) with h | h
    · rw [← h, add_zero]; exact div_self_le_one _
    · rw [div_le_one (by nlinarith)]; linarith

lemma triRefuse_of_lt {v q p : ℝ} (hv : 0 ≤ v) (h : v < p) : triRefuse v q p = 1 := by
  unfold triRefuse; rw [ite_eq_right (by linarith), ite_eq_left h]

lemma triRefuse_of_le {v q p : ℝ} (hp : 0 < p) (h : p ≤ v) :
    triRefuse v q p = (1 - q) * p / ((1 - q) * p + v * q) := by
  unfold triRefuse; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

lemma triRefuse_self {v q : ℝ} (hv : 0 < v) : triRefuse v q v = 1 - q := by
  rw [triRefuse_of_le hv le_rfl, show (1 - q) * v + v * q = v by ring, mul_div_assoc,
    div_self hv.ne', mul_one]

lemma list_prod_le_prod {α : Type*} (l : List α) {f g : α → ℝ} (h0 : ∀ a ∈ l, 0 ≤ f a)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have hl0 : 0 ≤ (l.map f).prod :=
      List.prod_nonneg (by simpa using fun b hb => h0 b (List.mem_cons_of_mem _ hb))
    exact mul_le_mul (h a (List.mem_cons_self ..))
      (ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb))
        (fun b hb => h b (List.mem_cons_of_mem _ hb)))
      hl0 ((h0 a (List.mem_cons_self ..)).trans (h a (List.mem_cons_self ..)))

lemma list_prod_nonneg_le_one {α : Type*} (l : List α) {f : α → ℝ} (h0 : ∀ a ∈ l, 0 ≤ f a)
    (h1 : ∀ a ∈ l, f a ≤ 1) : 0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ 1 := by
  refine ⟨List.prod_nonneg (by simpa using h0), ?_⟩
  have := list_prod_le_prod l h0 h1
  simpa using this

lemma triProd_nonneg {L : List (ℝ × ℝ)} (hL : Valid L) (x : ℝ) : 0 ≤ triProd L x :=
  (list_prod_nonneg_le_one L (fun a ha => triRefuse_nonneg (hL a ha).1 (hL a ha).2.1 (hL a ha).2.2)
    (fun a ha => triRefuse_le_one (hL a ha).1 (hL a ha).2.1 (hL a ha).2.2)).1

lemma triProd_le_one {L : List (ℝ × ℝ)} (hL : Valid L) (x : ℝ) : triProd L x ≤ 1 :=
  (list_prod_nonneg_le_one L (fun a ha => triRefuse_nonneg (hL a ha).1 (hL a ha).2.1 (hL a ha).2.2)
    (fun a ha => triRefuse_le_one (hL a ha).1 (hL a ha).2.1 (hL a ha).2.2)).2

lemma survProd_nonneg_le_one {L : List (ℝ × ℝ)} (hL : Valid L) :
    0 ≤ survProd L ∧ survProd L ≤ 1 :=
  list_prod_nonneg_le_one L (fun a ha => by linarith [(hL a ha).2.2])
    (fun a ha => by linarith [(hL a ha).2.1])

lemma seqRevenueList_nonneg {L : List (ℝ × ℝ)} (hL : Valid L) : 0 ≤ seqRevenueList L := by
  induction L with
  | nil => simp [seqRevenueList]
  | cons a l ih =>
    obtain ⟨⟨h1, h2, h3⟩, hl⟩ := hL.cons
    simp only [seqRevenueList]
    have := ih hl
    nlinarith

lemma seqRevenueList_le_sumVQ {L : List (ℝ × ℝ)} (hL : Valid L) : seqRevenueList L ≤ sumVQ L := by
  induction L with
  | nil => simp [seqRevenueList, sumVQ]
  | cons a l ih =>
    obtain ⟨⟨h1, h2, h3⟩, hl⟩ := hL.cons
    simp only [seqRevenueList, sumVQ, List.map_cons, List.sum_cons] at ih ⊢
    have h := ih hl
    have h0 := seqRevenueList_nonneg hl
    nlinarith

lemma seqRevenueList_append (l₁ l₂ : List (ℝ × ℝ)) :
    seqRevenueList (l₁ ++ l₂) = seqRevenueList l₁ + survProd l₁ * seqRevenueList l₂ := by
  induction l₁ with
  | nil => simp [seqRevenueList, survProd]
  | cons a l ih =>
    simp only [List.cons_append, seqRevenueList, ih, survProd, List.map_cons, List.prod_cons]
    ring

lemma excess_nonneg {L : List (ℝ × ℝ)} (hL : Valid L) (h1 : ∀ a ∈ L, 1 < a.1) :
    0 ≤ excess L := by
  induction L with
  | nil => simp [excess]
  | cons a l ih =>
    obtain ⟨⟨_, h2, h3⟩, hl⟩ := hL.cons
    simp only [excess]
    have := ih hl (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
    have := h1 a (List.mem_cons_self ..)
    nlinarith

end Lists

/-! ### From a regular environment to triangular parameters -/

section Environment

variable {ι : Type*} [Fintype ι]

/-- The pairs `(pᵢ, μᵢ(Ici pᵢ))` along an order: triangular parameters `(pᵢ, Pr[bᵢ ≥ pᵢ])` when
the `μ i` are probability laws and the prices are nonnegative (`valid_toTri`). For general
measures the second entries are the real values of masses, not necessarily probabilities. -/
noncomputable def toTri (μ : ι → Measure ℝ) (order : List ι) (price : ι → ℝ) : List (ℝ × ℝ) :=
  order.map fun i => (price i, acceptProb (μ i) (price i))

omit [Fintype ι] in
lemma seqRevenue_eq_toTri (μ : ι → Measure ℝ) (order : List ι) (price : ι → ℝ) :
    seqRevenue μ order price = seqRevenueList (toTri μ order price) := rfl

omit [Fintype ι] in
lemma valid_toTri {μ : ι → Measure ℝ} (hμ : ∀ i, IsValueLaw (μ i)) (order : List ι)
    {price : ι → ℝ} (hp : ∀ i, 0 ≤ price i) : Valid (toTri μ order price) := by
  intro a ha
  simp only [toTri, List.mem_map] at ha
  obtain ⟨i, -, rfl⟩ := ha
  have := (hμ i).isProb
  exact ⟨hp i, SingleItemPricing.acceptProb_nonneg _, SingleItemPricing.acceptProb_le_one _⟩

/-- **Lemma 2, anonymous part.** For regular value laws, a duplicate-free visit list and
nonnegative personal prices, at every nonnegative common price `x` the anonymous revenue of the
triangular parameters is no larger than that of the environment. The client test shows that
the duplicate-free order and the nonnegative common price cannot be dropped: listing a buyer
twice, or offering a negative common price, reverses the inequality. The nonnegative personal
prices are the chosen prices at which `refuseProb_le_triRefuse` applies (it needs `v ≥ 0`);
the test gives no counterexample without them. In Lemma 2 of Jin, Lu, Tang and Xiao the
triangular instance comes from an optimal sequential mechanism, its full optimal permutation of
all buyers and its prices; here the order is any duplicate-free list of buyers and the prices are
any nonnegative reals. -/
theorem triAP_toTri_le {μ : ι → Measure ℝ} (hμ : ∀ i, IsRegularLaw (μ i)) {order : List ι}
    (hnd : order.Nodup) {price : ι → ℝ} (hp : ∀ i, 0 ≤ price i) {x : ℝ} (hx : 0 ≤ x) :
    triAP (toTri μ order price) x ≤ anonymousRevenue μ x := by
  classical
  unfold triAP anonymousRevenue
  apply mul_le_mul_of_nonneg_left _ hx
  have hr0 : ∀ i, 0 ≤ refuseProb (μ i) x := fun i => refuseProb_nonneg _ _
  have hr1 : ∀ i, refuseProb (μ i) x ≤ 1 := fun i => by
    have := (hμ i).isProb; exact refuseProb_le_one _
  have h1 : (order.map fun i => refuseProb (μ i) x).prod ≤ triProd (toTri μ order price) x := by
    unfold triProd toTri
    rw [List.map_map]
    exact list_prod_le_prod order (fun i _ => hr0 i)
      (fun i _ => (hμ i).refuseProb_le_triRefuse (hp i) x)
  have h2 : ∏ i, refuseProb (μ i) x ≤ (order.map fun i => refuseProb (μ i) x).prod := by
    rw [← List.prod_toFinset _ hnd, ← Finset.prod_sdiff (Finset.subset_univ order.toFinset)]
    have hs : ∏ i ∈ Finset.univ \ order.toFinset, refuseProb (μ i) x ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => hr0 i) (fun i _ => hr1 i)
    have ht : 0 ≤ ∏ i ∈ order.toFinset, refuseProb (μ i) x :=
      Finset.prod_nonneg fun i _ => hr0 i
    nlinarith
  linarith

end Environment

/-! ### Scaling -/

lemma triRefuse_scale {A : ℝ} (hA : 0 < A) (v q x : ℝ) :
    triRefuse (v / A) q x = triRefuse v q (A * x) := by
  unfold triRefuse
  have e1 : (A * x ≤ 0) ↔ x ≤ 0 := by
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  have e2 : (v < A * x) ↔ (v / A < x) := by rw [div_lt_iff₀ hA, mul_comm]
  by_cases h1 : x ≤ 0
  · rw [ite_eq_left h1, ite_eq_left (e1.2 h1)]
  rw [ite_eq_right h1, ite_eq_right (fun h => h1 (e1.1 h))]
  by_cases h2 : v / A < x
  · rw [ite_eq_left h2, ite_eq_left (e2.2 h2)]
  rw [ite_eq_right h2, ite_eq_right (fun h => h2 (e2.1 h))]
  rw [div_eq_div_iff_comm_aux hA]
  where
  div_eq_div_iff_comm_aux {A : ℝ} (hA : 0 < A) {q x v : ℝ} :
      (1 - q) * x / ((1 - q) * x + v / A * q) =
        (1 - q) * (A * x) / ((1 - q) * (A * x) + v * q) := by
    have : (1 - q) * (A * x) + v * q = A * ((1 - q) * x + v / A * q) := by
      field_simp
    rw [this, mul_left_comm, mul_div_mul_left _ _ hA.ne']

/-- Rescale all `v` by `1 / A`. -/
noncomputable def scaleTri (A : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.map fun a => (a.1 / A, a.2)

lemma seqRevenueList_scale {A : ℝ} (hA : 0 < A) (L : List (ℝ × ℝ)) :
    seqRevenueList (scaleTri A L) = seqRevenueList L / A := by
  induction L with
  | nil => simp [seqRevenueList, scaleTri]
  | cons a l ih =>
    simp only [scaleTri, List.map_cons, seqRevenueList] at ih ⊢
    rw [ih]; field_simp

lemma triProd_scale {A : ℝ} (hA : 0 < A) (L : List (ℝ × ℝ)) (x : ℝ) :
    triProd (scaleTri A L) x = triProd L (A * x) := by
  simp only [triProd, scaleTri, List.map_map, Function.comp_def, triRefuse_scale hA]

lemma valid_scale {A : ℝ} (hA : 0 < A) {L : List (ℝ × ℝ)} (hL : Valid L) :
    Valid (scaleTri A L) := by
  intro a ha
  simp only [scaleTri, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact ⟨div_nonneg (hL b hb).1 hA.le, (hL b hb).2⟩

lemma triAP_scale_le {A : ℝ} (hA : 0 < A) {L : List (ℝ × ℝ)}
    (hfeas : ∀ x, 0 ≤ x → triAP L x ≤ A) {x : ℝ} (hx : 0 ≤ x) : triAP (scaleTri A L) x ≤ 1 := by
  have h := hfeas (A * x) (mul_nonneg hA.le hx)
  unfold triAP at h ⊢
  rw [triProd_scale hA]
  have : A * (x * (1 - triProd L (A * x))) ≤ A * 1 := by nlinarith
  exact le_of_mul_le_mul_left this hA

/-! ### Ordering -/

lemma seqRevenueList_swap {a b : ℝ × ℝ} (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hab : a.1 ≤ b.1)
    (l : List (ℝ × ℝ)) : seqRevenueList (a :: b :: l) ≤ seqRevenueList (b :: a :: l) := by
  simp only [seqRevenueList]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hab)]

lemma seqRevenueList_le_orderedInsert (a : ℝ × ℝ) {l : List (ℝ × ℝ)} (hl : Valid (a :: l)) :
    seqRevenueList (a :: l) ≤ seqRevenueList (l.orderedInsert GeFst a) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.orderedInsert_cons]
    split_ifs with h
    · exact le_rfl
    · have hb := hl b (by simp)
      have ha := hl a (by simp)
      have hab : a.1 ≤ b.1 := by unfold GeFst at h; push Not at h; exact h.le
      refine (seqRevenueList_swap ha.2.1 hb.2.1 hab l).trans ?_
      simp only [seqRevenueList]
      have := ih (fun c hc => hl c (by
        simp only [List.mem_cons] at hc ⊢; rcases hc with h | h <;> simp [h]))
      simp only [seqRevenueList] at this ⊢
      nlinarith [hb.2.2]

lemma valid_of_perm {l l' : List (ℝ × ℝ)} (h : l.Perm l') (hl : Valid l) : Valid l' :=
  fun a ha => hl a (h.mem_iff.2 ha)

lemma seqRevenueList_le_insertionSort {L : List (ℝ × ℝ)} (hL : Valid L) :
    seqRevenueList L ≤ seqRevenueList (L.insertionSort GeFst) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨⟨h1, h2, h3⟩, hl⟩ := hL.cons
    rw [List.insertionSort_cons]
    have hs := ih hl
    have hv : Valid (a :: l.insertionSort GeFst) := by
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨h1, h2, h3⟩
      · exact hl b ((List.perm_insertionSort GeFst l).mem_iff.1 hb)
    refine le_trans ?_ (seqRevenueList_le_orderedInsert a hv)
    simp only [seqRevenueList]
    nlinarith

lemma triProd_perm {l l' : List (ℝ × ℝ)} (h : l.Perm l') (x : ℝ) : triProd l x = triProd l' x :=
  (h.map _).prod_eq

/-! ### Splitting off the unit of the limiting triangular law (Lemma 11) -/

lemma exists_split {c : ℝ} (hc : 0 ≤ c) :
    ∀ {L : List (ℝ × ℝ)}, c < sumVQ L →
      ∃ pre a post, L = pre ++ a :: post ∧ sumVQ pre ≤ c ∧ c < sumVQ pre + a.1 * a.2 := by
  intro L
  induction L generalizing c with
  | nil => intro h; simp [sumVQ] at h; linarith
  | cons b l ih =>
    intro h
    by_cases hb : c < b.1 * b.2
    · exact ⟨[], b, l, rfl, by simp [sumVQ, hc], by simpa [sumVQ] using hb⟩
    · push Not at hb
      simp only [sumVQ, List.map_cons, List.sum_cons] at h
      obtain ⟨pre, a, post, rfl, h1, h2⟩ := ih (c := c - b.1 * b.2) (by linarith)
        (by simp only [sumVQ]; linarith)
      refine ⟨b :: pre, a, post, rfl, ?_, ?_⟩
      · simp only [sumVQ, List.map_cons, List.sum_cons] at h1 ⊢; linarith
      · simp only [sumVQ, List.map_cons, List.sum_cons] at h2 ⊢; linarith

lemma triProd_cons (a : ℝ × ℝ) (l : List (ℝ × ℝ)) (x : ℝ) :
    triProd (a :: l) x = triRefuse a.1 a.2 x * triProd l x := by
  simp [triProd]

lemma triProd_append (l₁ l₂ : List (ℝ × ℝ)) (x : ℝ) :
    triProd (l₁ ++ l₂) x = triProd l₁ x * triProd l₂ x := by
  simp [triProd]

lemma triProd_le_of_ge {x : ℝ} (hx : 0 < x) :
    ∀ {l : List (ℝ × ℝ)}, Valid l → (∀ a ∈ l, x ≤ a.1) → triProd l x ≤ x / (x + sumVQ l) := by
  intro l
  induction l with
  | nil => intro _ _; simp [triProd, sumVQ, div_self hx.ne']
  | cons a l ih =>
    intro hv hge
    obtain ⟨⟨h1, h2, h3⟩, hl⟩ := hv.cons
    have hS : 0 ≤ sumVQ l := by
      unfold sumVQ
      exact List.sum_nonneg (by
        intro y hy; simp only [List.mem_map] at hy; obtain ⟨b, hb, rfl⟩ := hy
        exact mul_nonneg (hl b hb).1 (hl b hb).2.1)
    have hpl := ih hl (fun b hb => hge b (List.mem_cons_of_mem _ hb))
    have hxa : x ≤ a.1 := hge a (List.mem_cons_self ..)
    have hpl0 : 0 ≤ triProd l x := triProd_nonneg hl x
    simp only [triProd, List.map_cons, List.prod_cons, sumVQ, List.sum_cons] at hpl ⊢
    rw [triRefuse_of_le hx hxa]
    set P := (List.map (fun a => triRefuse a.1 a.2 x) l).prod
    set S := (List.map (fun a => a.1 * a.2) l).sum
    have hva : 0 ≤ a.1 * a.2 := mul_nonneg h1 h2
    have hD : 0 < (1 - a.2) * x + a.1 * a.2 := by
      rcases eq_or_lt_of_le h3 with h | h
      · rw [h]; nlinarith
      · nlinarith
    have hfac : (1 - a.2) * x / ((1 - a.2) * x + a.1 * a.2) ≤ x / (x + a.1 * a.2) := by
      rw [div_le_div_iff₀ hD (by linarith)]
      nlinarith [mul_nonneg hva hx.le, mul_nonneg (mul_nonneg hva hx.le) h2]
    have hfac0 : 0 ≤ x / (x + a.1 * a.2) := div_nonneg hx.le (by linarith)
    calc (1 - a.2) * x / ((1 - a.2) * x + a.1 * a.2) * P
        ≤ x / (x + a.1 * a.2) * (x / (x + S)) := by
          apply mul_le_mul hfac hpl hpl0 hfac0
      _ ≤ x / (x + (a.1 * a.2 + S)) := by
          have hS' : 0 ≤ S := hS
          have hxS : 0 < x + S := by linarith
          have hxa' : 0 < x + a.1 * a.2 := by linarith
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hxa' hxS) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hx.le hva) hS']

/-- **Lemma 11 (finite form).** A sorted triangular list with anonymous revenue at most `1`
either has `seqRevenueList` at most `1`, or one unit of it can be charged to the limiting
triangular law `TRI(∞)` with CDF `x ↦ x/(1+x)` for `x ≥ 0` and `0` below: there is a sorted list
`L'` with `seqRevenueList L ≤ 1 + seqRevenueList L'` such that `L'` together with `TRI(∞)` still
has anonymous revenue at most `1` at every price `x > 0`. The source states the anonymous
constraint for prices in `(1, ∞)`; for a `Valid` list it holds at every price in `(0, 1]` anyway.

This corrects two points of the proof of Lemma 11 in Appendix C.3 of Jin, Lu, Tang and Xiao.
Its first revenue comparison is printed in the reverse direction; the argument needs the one
proved here, in which the objective does not decrease. Its range of prices where only `TRI(∞)`
counts includes the split buyer's value, where that buyer still accepts because a tie buys;
here only prices strictly above that value see `TRI(∞)` alone. The client test checks both
points on the list `[(2, 2/5), (1, 1/2)]`. -/
theorem exists_equalRevenue_reduction {L : List (ℝ × ℝ)} (hL : Valid L)
    (hs : L.Pairwise GeFst) (hfeas : ∀ x, 0 < x → triAP L x ≤ 1) :
    seqRevenueList L ≤ 1 ∨
      ∃ L' : List (ℝ × ℝ), Valid L' ∧ L'.Pairwise GeFst ∧
        seqRevenueList L ≤ 1 + seqRevenueList L' ∧
        ∀ x, 0 < x → x * (1 - x / (x + 1) * triProd L' x) ≤ 1 := by
  by_cases h1 : sumVQ L ≤ 1
  · exact Or.inl ((seqRevenueList_le_sumVQ hL).trans h1)
  right
  push Not at h1
  obtain ⟨pre, a, post, rfl, hpre, hpa⟩ := exists_split zero_le_one h1
  have hvpre : Valid pre := hL.of_subset (fun b hb => by simp [hb])
  have hvpost : Valid post := hL.of_subset (fun b hb => by simp [hb])
  obtain ⟨ha1, ha2, ha3⟩ := hL a (by simp)
  set S := sumVQ pre
  set vk := a.1
  set qk := a.2
  have hS0 : 0 ≤ S := by
    unfold S sumVQ
    exact List.sum_nonneg (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨b, hb, rfl⟩ := hy
      exact mul_nonneg (hvpre b hb).1 (hvpre b hb).2.1)
  have hvq : 0 < vk * qk := by linarith
  have hvk : 0 < vk := by
    rcases eq_or_lt_of_le ha1 with h | h
    · rw [← h, zero_mul] at hvq; exact absurd hvq (lt_irrefl 0)
    · exact h
  -- `vk * qk ≤ 1` from the anonymous price `vk`
  have hvq1 : vk * qk ≤ 1 := by
    have h := hfeas vk hvk
    unfold triAP at h
    rw [triProd_append, triProd_cons, triRefuse_self hvk] at h
    have hp0 := triProd_nonneg hvpre vk
    have hp1 := triProd_le_one hvpre vk
    have hq0 : 0 ≤ triProd post vk := triProd_nonneg hvpost vk
    have hq1 : triProd post vk ≤ 1 := triProd_le_one hvpost vk
    have : triProd pre vk * ((1 - qk) * triProd post vk) ≤ 1 - qk := by
      have h' : 0 ≤ 1 - qk := by linarith
      calc _ ≤ 1 * ((1 - qk) * 1) := by
            apply mul_le_mul hp1 (mul_le_mul_of_nonneg_left hq1 h') (by positivity) zero_le_one
        _ = 1 - qk := by ring
    nlinarith
  set qb := (S + vk * qk - 1) / vk with hqb
  have hqb0 : 0 < qb := div_pos (by linarith) hvk
  have hqbk : qb ≤ qk := by
    rw [hqb, div_le_iff₀ hvk]; nlinarith
  have hvqb : vk * qb = S + vk * qk - 1 := by rw [hqb]; field_simp
  -- order facts
  have hsorted := hs
  rw [List.pairwise_append, List.pairwise_cons] at hsorted
  obtain ⟨hspre, ⟨hapost, hspost⟩, hcross⟩ := hsorted
  have hpre_ge : ∀ b ∈ pre, vk ≤ b.1 := fun b hb => hcross b hb a (by simp)
  have hpost_le : ∀ b ∈ post, b.1 ≤ vk := fun b hb => hapost b hb
  refine ⟨(vk, qb) :: post, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨ha1, hqb0.le, hqbk.trans ha3⟩
    · exact hvpost b hb
  · rw [List.pairwise_cons]
    exact ⟨fun b hb => hpost_le b hb, hspost⟩
  · rw [seqRevenueList_append]
    simp only [seqRevenueList]
    have h1 := seqRevenueList_le_sumVQ hvpre
    obtain ⟨hP0, hP1⟩ := survProd_nonneg_le_one hvpre
    have h0 := seqRevenueList_nonneg hvpost
    change seqRevenueList pre + survProd pre * (vk * qk + (1 - qk) * seqRevenueList post)
      ≤ 1 + (vk * qb + (1 - qb) * seqRevenueList post)
    have e1 : survProd pre * (vk * qk) ≤ vk * qk := by nlinarith
    have e2 : survProd pre * ((1 - qk) * seqRevenueList post) ≤ (1 - qb) * seqRevenueList post := by
      have : survProd pre * (1 - qk) ≤ 1 - qb := by nlinarith
      nlinarith
    nlinarith
  · intro x hx
    by_cases hxv : vk < x
    · have hp : triProd ((vk, qb) :: post) x = 1 := by
        rw [triProd_cons, triRefuse_of_lt ha1 hxv, one_mul]
        unfold triProd
        apply List.prod_eq_one
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨b, hb, rfl⟩ := hy
        exact triRefuse_of_lt (hvpost b hb).1 ((hpost_le b hb).trans_lt hxv)
      rw [hp, mul_one]
      have : x * (1 - x / (x + 1)) = x / (x + 1) := by field_simp; ring
      rw [this, div_le_one (by linarith)]; linarith
    push Not at hxv
    have hf := hfeas x hx
    unfold triAP at hf
    refine le_trans ?_ hf
    apply mul_le_mul_of_nonneg_left _ hx.le
    rw [triProd_append, triProd_cons, triProd_cons]
    set Q := triProd post x
    have hQ0 : 0 ≤ Q := triProd_nonneg hvpost x
    have hpre := triProd_le_of_ge hx hvpre (fun b hb => hxv.trans (hpre_ge b hb))
    have hpre0 := triProd_nonneg hvpre x
    -- the key inequality on the split buyer
    have key : triProd pre x * triRefuse vk qk x ≤ x / (x + 1) * triRefuse vk qb x := by
      rw [triRefuse_of_le hx hxv, triRefuse_of_le hx hxv]
      have hbase0 : 0 ≤ (1 - qk) * x / ((1 - qk) * x + vk * qk) :=
        div_nonneg (by nlinarith) (by nlinarith)
      refine le_trans (mul_le_mul_of_nonneg_right hpre hbase0) ?_
      rcases eq_or_lt_of_le ha3 with hq1 | hq1
      · rw [hq1]; simp only [sub_self, zero_mul, zero_div, mul_zero]
        apply mul_nonneg (div_nonneg hx.le (by linarith))
        apply div_nonneg <;> nlinarith
      set α := 1 - qk
      set β := 1 - qb
      have hα : 0 < α := by simp only [α]; linarith
      have hαβ : α ≤ β := by simp only [α, β]; linarith
      have hβ1 : β ≤ 1 := by simp only [β]; linarith
      have hD1 : 0 < α * x + vk * qk := by positivity
      have hD2 : 0 < β * x + vk * qb := by nlinarith
      rw [hvqb] at hD2 ⊢
      rw [div_mul_div_comm, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by nlinarith)]
      have hS1 : 0 ≤ 1 - S := by linarith
      have hA1 : 0 ≤ 1 - vk * qk := by linarith
      have hk : 0 ≤ x * (vk * qk * (β - α) + (1 - S) * α * (1 - β)) + (β - α) * (vk * qk) * S
          + α * (1 - S) * (1 - vk * qk) := by
        have := mul_nonneg hvq.le (sub_nonneg.2 hαβ)
        have := mul_nonneg (mul_nonneg hS1 hα.le) (sub_nonneg.2 hβ1)
        positivity
      nlinarith [mul_nonneg (mul_nonneg hx.le hx.le) hk]
    apply sub_le_sub_left
    change triProd pre x * (triRefuse vk qk x * Q) ≤ x / (x + 1) * (triRefuse vk qb x * Q)
    calc triProd pre x * (triRefuse vk qk x * Q) = (triProd pre x * triRefuse vk qk x) * Q := by
          ring
      _ ≤ (x / (x + 1) * triRefuse vk qb x) * Q := mul_le_mul_of_nonneg_right key hQ0
      _ = x / (x + 1) * (triRefuse vk qb x * Q) := by ring

/-! ### The deterministic unit value -/

/-- The buyers that matter after adding a deterministic value `1`: `v > 1` and `q > 0`. -/
noncomputable def Keep (a : ℝ × ℝ) : Bool := decide (1 < a.1) && decide (0 < a.2)

lemma seqRevenueList_le_one_add_excess {L : List (ℝ × ℝ)} (hL : Valid L) :
    seqRevenueList L ≤ 1 + excess (L.filter Keep) := by
  induction L with
  | nil => simp [seqRevenueList, excess]
  | cons a l ih =>
    obtain ⟨⟨h1, h2, h3⟩, hl⟩ := hL.cons
    have ih := ih hl
    have hT0 : 0 ≤ excess (l.filter Keep) :=
      excess_nonneg (hl.of_subset fun b hb => List.mem_of_mem_filter hb)
        (fun b hb => by
          have := List.of_mem_filter hb
          simp only [Keep, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1)
    by_cases hk : Keep a
    · rw [List.filter_cons_of_pos hk]
      simp only [seqRevenueList, excess]
      nlinarith
    · rw [List.filter_cons_of_neg hk]
      simp only [Keep, Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_lt] at hk
      simp only [seqRevenueList]
      rcases hk with hk | hk
      · nlinarith
      · have : a.2 = 0 := le_antisymm hk h2
        rw [this]; linarith

lemma triProd_le_filter {L : List (ℝ × ℝ)} (hL : Valid L) (p : ℝ × ℝ → Bool) (x : ℝ) :
    triProd L x ≤ triProd (L.filter p) x := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨⟨h1, h2, h3⟩, hl⟩ := hL.cons
    have ih := ih hl
    have t0 := triRefuse_nonneg (p := x) h1 h2 h3
    have t1 := triRefuse_le_one (p := x) h1 h2 h3
    have hl0 := triProd_nonneg hl x
    by_cases hp : p a
    · rw [List.filter_cons_of_pos hp]
      simp only [triProd, List.map_cons, List.prod_cons] at ih hl0 ⊢
      exact mul_le_mul_of_nonneg_left ih t0
    · rw [List.filter_cons_of_neg hp]
      simp only [triProd, List.map_cons, List.prod_cons] at ih hl0 ⊢
      nlinarith

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
