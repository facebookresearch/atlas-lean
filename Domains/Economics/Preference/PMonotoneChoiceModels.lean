/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.SwapsIndex
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Random utility models are weakly P-monotone and tremble models are P-monotone

On a finite set `X` of alternatives with a preference `P` (a `MathlibExt.Order.StrictTotalOrder`),
a stochastic choice model gives, for each menu `A`, the probability `ρ A a` of choosing each
`a ∈ A`. Together with a probability distribution `r` on the menus with at least two elements, it
generates the collection of observations with frequencies `r A * ρ A a` (a `Collection`).
`pMonotone_randomUtility_trembles` shows that this collection is weakly `P`-monotone for random
utility models with independent and identically distributed noise whose law gives every value
probability zero, and `P`-monotone (`Collection.IsPMonotone`) for the perfect and the proper
tremble models with tremble probabilities below one half.

## Implementation notes

* A collection is built from `r` and choice probabilities that are nonnegative and add up to one on
  every menu with at least two elements; `r` vanishes on the other menus.
* Random utility: the noise of a menu `A` is a family `ε A : X → Ω → ℝ` of which only the
  coordinates in `A` matter, and the hypotheses concern only those coordinates. Exchanging the
  noise of `x` and `y` preserves the joint law of the coordinates in `A` (a product of equal
  laws), and sends every outcome in which `y` wins to one in which `x` wins when `u y < u x`. Ties
  have probability zero, since two independent coordinates whose laws give every value
  probability zero are equal with probability zero, so the winning probabilities add up to one.
* Trembles: the rank `k_A(a)`, the number of elements of `A` ranked above `a`, takes each of the
  values `0, …, |A| - 1` once on `A`, which gives the sums of the choice probabilities. If
  `x P y`, then `k_A(x) < k_A(y)`, which gives the weak inequality on every menu, and on the menu
  `{x, y}` the probabilities are `1 - μ` and `μ`, which gives the strict one.

## References

* [J. Apesteguia and M. A. Ballester, *A Measure of Rationality and Welfare* (Section IV,
  pp. 1288–1291, Proposition 1)][apesteguia2015measure]
-/

@[expose] public section

namespace MathlibExt.Economics.Preference.SwapsIndex

open MathlibExt.Order MeasureTheory ProbabilityTheory

universe u

/-! ### Winning probabilities of independent and identically distributed noise -/

section RandomUtility

variable {Ω : Type*} [MeasurableSpace Ω] {pr : Measure Ω} [IsProbabilityMeasure pr] {ι : Type*}

-- The event that `a` has the strictly highest perturbed value.
private def winSet (v : ι → ℝ) (a : ι) : Set (ι → ℝ) := {e | ∀ z, z ≠ a → v z + e z < v a + e a}

private theorem measurableSet_winSet [Countable ι] (v : ι → ℝ) (a : ι) :
    MeasurableSet (winSet v a) := by
  have : winSet v a = ⋂ z, {e : ι → ℝ | z ≠ a → v z + e z < v a + e a} := by
    ext e; simp [winSet]
  rw [this]
  refine MeasurableSet.iInter fun z => ?_
  by_cases hz : z = a
  · simp [hz]
  · simp only [hz, ne_eq, not_false_eq_true, forall_const]
    exact measurableSet_lt (measurable_const.add (measurable_pi_apply z))
      (measurable_const.add (measurable_pi_apply a))

-- The joint law of an i.i.d. family is invariant under swapping two coordinates, so the better
-- alternative wins at least as often.
private theorem winProb_le [Finite ι] (ε : ι → Ω → ℝ) (hm : ∀ i, Measurable (ε i))
    (hind : iIndepFun ε pr) (hid : ∀ i j, IdentDistrib (ε i) (ε j) pr pr) (v : ι → ℝ) {x y : ι}
    (hxy : v y < v x) :
    pr ((fun ω i => ε i ω) ⁻¹' winSet v y) ≤ pr ((fun ω i => ε i ω) ⁻¹' winSet v x) := by
  classical
  have := Fintype.ofFinite ι
  have hjoint : pr.map (fun ω i => ε i ω) = Measure.pi (fun _ : ι => pr.map (ε x)) := by
    rw [hind.map_fun_eq_pi_map fun i => (hm i).aemeasurable]
    congr 1
    funext i
    exact (hid i x).map_eq
  have hmeas : Measurable (fun ω i => ε i ω) := Measurable.of_eval hm
  rw [← Measure.map_apply hmeas (measurableSet_winSet v y),
    ← Measure.map_apply hmeas (measurableSet_winSet v x), hjoint]
  set μ := pr.map (ε x)
  let σ : ι ≃ ι := Equiv.swap x y
  have hpres := measurePreserving_piCongrLeft (fun _ : ι => μ) σ
  -- `piCongrLeft` with constant fibres is precomposition with `σ.symm`.
  have hcoe : ∀ e : ι → ℝ, (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ) e = e ∘ σ.symm := by
    intro e
    funext i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hsub : winSet v y ⊆ (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ) ⁻¹' winSet v x := by
    intro e he
    simp only [Set.mem_preimage, hcoe]
    intro z hz
    have hσx : σ.symm x = y := by simp [σ, Equiv.swap_apply_left]
    simp only [Function.comp_apply, hσx]
    by_cases hzy : z = y
    · subst hzy
      have hσy : σ.symm z = x := by simp [σ, Equiv.swap_apply_right]
      rw [hσy]
      have := he x (fun h => hz (h ▸ rfl))
      linarith
    · have hσz : σ.symm z = z := by
        simp [σ, Equiv.swap_apply_of_ne_of_ne hz hzy]
      rw [hσz]
      have := he z hzy
      linarith
  calc Measure.pi (fun _ : ι => μ) (winSet v y)
      ≤ Measure.pi (fun _ : ι => μ)
          ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ) ⁻¹' winSet v x) := measure_mono hsub
    _ = Measure.pi (fun _ : ι => μ) (winSet v x) :=
        hpres.measure_preimage (measurableSet_winSet v x).nullMeasurableSet

-- With independent coordinates whose laws give every value probability zero, ties are null.
private theorem tie_null (ε : ι → Ω → ℝ) (hm : ∀ i, Measurable (ε i)) (hind : iIndepFun ε pr)
    (hna : ∀ i, NullSingletonClass (pr.map (ε i))) (v : ι → ℝ) {a z : ι} (haz : a ≠ z) :
    pr {ω | v z + ε z ω = v a + ε a ω} = 0 := by
  have hpair : IndepFun (ε a) (ε z) pr := hind.indepFun haz
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map (hm a).aemeasurable
    (hm z).aemeasurable).mp hpair
  have hmeas : Measurable (fun ω => (ε a ω, ε z ω)) := (hm a).prodMk (hm z)
  let S : Set (ℝ × ℝ) := {p | v z + p.2 = v a + p.1}
  have hS : MeasurableSet S := measurableSet_eq_fun (measurable_const.add measurable_snd)
    (measurable_const.add measurable_fst)
  have hpre : {ω | v z + ε z ω = v a + ε a ω} = (fun ω => (ε a ω, ε z ω)) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply hmeas hS, hjoint]
  rw [Measure.prod_apply_symm hS]
  have := hna a
  have h0 : (fun y : ℝ => (pr.map (ε a)) ((fun x => (x, y)) ⁻¹' S)) = fun _ => 0 := by
    funext y
    have : (fun x : ℝ => (x, y)) ⁻¹' S = {v z + y - v a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [this, measure_singleton]
  rw [h0, lintegral_zero]

-- The winning events partition the sample space up to the null tie event.
private theorem sum_winProb_eq_one [Fintype ι] [Nonempty ι] (ε : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (ε i)) (hind : iIndepFun ε pr)
    (hna : ∀ i, NullSingletonClass (pr.map (ε i))) (v : ι → ℝ) :
    ∑ a, pr ((fun ω i => ε i ω) ⁻¹' winSet v a) = 1 := by
  classical
  have hmeas : Measurable (fun ω i => ε i ω) := Measurable.of_eval hm
  set W : ι → Set Ω := fun a => (fun ω i => ε i ω) ⁻¹' winSet v a with hW
  have hWm : ∀ a, MeasurableSet (W a) := fun a => hmeas (measurableSet_winSet v a)
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint W := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun ω ha hb => ?_
    have h1 := ha b (Ne.symm hab)
    have h2 := hb a hab
    simp only at h1 h2
    linarith
  rw [← measure_biUnion_finset hdisj fun a _ => hWm a]
  -- the complement of the union lies in the finite union of tie events
  let T : Set Ω := ⋃ a : ι, ⋃ z : ι, ⋃ (_ : a ≠ z), {ω | v z + ε z ω = v a + ε a ω}
  have hT : pr T = 0 := by
    refine measure_iUnion_null fun a => measure_iUnion_null fun z =>
      measure_iUnion_null fun haz => ?_
    exact tie_null ε hm hind hna v haz
  have hsub : (⋃ a ∈ (Finset.univ : Finset ι), W a)ᶜ ⊆ T := by
    intro ω hω
    by_contra hnt
    apply hω
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun i => v i + ε i ω)
      Finset.univ_nonempty
    refine Set.mem_biUnion (Finset.mem_univ a) ?_
    intro z hz
    have hle := ha z (Finset.mem_univ z)
    have hne : v z + ε z ω ≠ v a + ε a ω := fun h =>
      hnt (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨Ne.symm hz, h⟩⟩⟩)
    exact lt_of_le_of_ne hle hne
  have hU : MeasurableSet (⋃ a ∈ (Finset.univ : Finset ι), W a) :=
    Finset.measurableSet_biUnion _ fun a _ => hWm a
  have hc : pr (⋃ a ∈ (Finset.univ : Finset ι), W a)ᶜ = 0 := measure_mono_null hsub hT
  exact (prob_compl_eq_zero_iff hU).mp hc

end RandomUtility

/-! ### Random utility on a menu -/

section RandomUtilityMenus

variable {X : Type*} {Ω : Type*}

-- The event that `a` wins in the menu `A` is the preimage of the winning set of `a` under the
-- noise of the menu, indexed by its elements.
private theorem winEvent_eq (u : X → ℝ) (ε : Finset X → X → Ω → ℝ) (A : Finset X) {a : X}
    (ha : a ∈ A) :
    {ω | ∀ z ∈ A, z ≠ a → u z + ε A z ω < u a + ε A a ω} =
      (fun ω (i : A) => ε A i ω) ⁻¹' winSet (fun i : A => u i) ⟨a, ha⟩ := by
  ext ω
  refine ⟨fun h i hi => h i i.2 fun h' => hi (Subtype.ext h'),
    fun h z hz hza => h ⟨z, hz⟩ fun h' => hza (congrArg Subtype.val h')⟩

variable [MeasurableSpace Ω] {pr : Measure Ω}

-- In a nonempty menu the winning probabilities add up to one.
private theorem sum_win_eq_one [IsProbabilityMeasure pr] (u : X → ℝ) (ε : Finset X → X → Ω → ℝ)
    (hm : ∀ A, ∀ x ∈ A, Measurable (ε A x))
    (hind : ∀ A : Finset X, iIndepFun (fun i : A => ε A i) pr)
    (hna : ∀ A, ∀ x ∈ A, NullSingletonClass (pr.map (ε A x))) (A : Finset X)
    (hA : A.Nonempty) :
    ∑ a ∈ A, (pr {ω | ∀ z ∈ A, z ≠ a → u z + ε A z ω < u a + ε A a ω}).toReal = 1 := by
  have : Nonempty A := hA.to_subtype
  have h := sum_winProb_eq_one (fun i : A => ε A i) (fun i => hm A i i.2) (hind A)
    (fun i => hna A i i.2) (fun i : A => u i)
  rw [← Finset.sum_coe_sort A, ← ENNReal.toReal_one, ← h,
    ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [winEvent_eq u ε A i.2]

-- The better alternative wins at least as often.
private theorem win_le [IsProbabilityMeasure pr] (u : X → ℝ) (ε : Finset X → X → Ω → ℝ)
    (hm : ∀ A, ∀ x ∈ A, Measurable (ε A x))
    (hind : ∀ A : Finset X, iIndepFun (fun i : A => ε A i) pr)
    (hid : ∀ A, ∀ x ∈ A, ∀ y ∈ A, IdentDistrib (ε A x) (ε A y) pr pr) (A : Finset X) {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : u y < u x) :
    (pr {ω | ∀ z ∈ A, z ≠ y → u z + ε A z ω < u y + ε A y ω}).toReal ≤
      (pr {ω | ∀ z ∈ A, z ≠ x → u z + ε A z ω < u x + ε A x ω}).toReal := by
  rw [winEvent_eq u ε A hx, winEvent_eq u ε A hy]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (winProb_le (fun i : A => ε A i) (fun i => hm A i i.2) (hind A)
      (fun i j => hid A i i.2 j j.2) (fun i : A => u i) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy)

end RandomUtilityMenus

/-! ### Collections of observations from menu and choice probabilities -/

section Choice

variable {X : Type*}

-- The collection whose frequency of the observation `(A, a)` is `r A * ρ A a`.
private noncomputable def ofChoice [Fintype X] (r : Finset X → ℝ) (hr0 : ∀ A, 0 ≤ r A)
    (hr1 : ∑ A, r A = 1) (hr2 : ∀ A : Finset X, A.card < 2 → r A = 0) (ρ : Finset X → X → ℝ)
    (hρ0 : ∀ A : Finset X, 2 ≤ A.card → ∀ a ∈ A, 0 ≤ ρ A a)
    (hρ1 : ∀ A : Finset X, 2 ≤ A.card → ∑ a ∈ A, ρ A a = 1) : Collection X where
  freq A a := by classical exact if a ∈ A then r A * ρ A a else 0
  freq_nonneg A a ha := by
    classical
    simp only [ha, ite_true]
    by_cases h : A.card < 2
    · rw [hr2 A h, zero_mul]
    · exact mul_nonneg (hr0 A) (hρ0 A (by omega) a ha)
  sum_freq := by
    classical
    rw [← hr1]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : ∑ a ∈ A, (if a ∈ A then r A * ρ A a else 0) = r A * ∑ a ∈ A, ρ A a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha => ite_eq_left ha
    rw [hA]
    by_cases h : A.card < 2
    · rw [hr2 A h, zero_mul]
    · rw [hρ1 A (by omega), mul_one]
  freq_eq_zero_of_not_mem A a ha := by
    classical
    exact ite_eq_right ha

-- Every collection with these frequencies exists.
private theorem exists_collection [Fintype X] (r : Finset X → ℝ) (hr0 : ∀ A, 0 ≤ r A)
    (hr1 : ∑ A, r A = 1) (hr2 : ∀ A : Finset X, A.card < 2 → r A = 0) (ρ : Finset X → X → ℝ)
    (hρ0 : ∀ A : Finset X, 2 ≤ A.card → ∀ a ∈ A, 0 ≤ ρ A a)
    (hρ1 : ∀ A : Finset X, 2 ≤ A.card → ∑ a ∈ A, ρ A a = 1) :
    ∃ f : Collection X, ∀ A, ∀ a ∈ A, f.freq A a = r A * ρ A a :=
  ⟨ofChoice r hr0 hr1 hr2 ρ hρ0 hρ1, fun _ _ ha => by classical exact ite_eq_left ha⟩

-- If `ρ A y ≤ ρ A x` on every menu that contains `x` and `y`, then `y` is chosen from those menus
-- at most as often as `x`.
private theorem sum_freq_le_of_le [Fintype X] [DecidableEq X] {f : Collection X}
    {r : Finset X → ℝ} {ρ : Finset X → X → ℝ} (hr0 : ∀ A, 0 ≤ r A)
    (hf : ∀ A, ∀ a ∈ A, f.freq A a = r A * ρ A a) {x y : X}
    (h : ∀ A : Finset X, {x, y} ⊆ A → ρ A y ≤ ρ A x) :
    ∑ A ∈ Finset.univ.filter (fun A => {x, y} ⊆ A), f.freq A y ≤
      ∑ A ∈ Finset.univ.filter (fun A => {x, y} ⊆ A), f.freq A x := by
  refine Finset.sum_le_sum fun A hA => ?_
  have hA' : {x, y} ⊆ A := (Finset.mem_filter.mp hA).2
  rw [hf A x (hA' (by simp)), hf A y (hA' (by simp))]
  exact mul_le_mul_of_nonneg_left (h A hA') (hr0 A)

-- The weak inequality on every menu and the strict one on the menu of the pair give
-- `P`-monotonicity.
private theorem isPMonotone_of_le_of_lt [Fintype X] [DecidableEq X] {P : StrictTotalOrder X}
    {f : Collection X} {r : Finset X → ℝ} {ρ : Finset X → X → ℝ} (hr0 : ∀ A, 0 ≤ r A)
    (hρ1 : ∀ A : Finset X, 2 ≤ A.card → ∑ a ∈ A, ρ A a = 1)
    (hf : ∀ A, ∀ a ∈ A, f.freq A a = r A * ρ A a)
    (hle : ∀ x y, P.lt x y → ∀ A : Finset X, {x, y} ⊆ A → ρ A y ≤ ρ A x)
    (hlt : ∀ x y, P.lt x y → ρ {x, y} y < ρ {x, y} x) : f.IsPMonotone P := by
  intro x y hxy
  have hne : x ≠ y := fun h => P.irrefl x (h ▸ hxy)
  refine ⟨sum_freq_le_of_le hr0 hf (hle x y hxy), fun hpos => ?_⟩
  have hsum : ∑ a ∈ ({x, y} : Finset X), f.freq {x, y} a = r {x, y} := by
    rw [Finset.sum_congr rfl fun a ha => hf {x, y} a ha, ← Finset.mul_sum,
      hρ1 _ (Finset.card_pair hne).ge, mul_one]
  rw [hsum] at hpos
  apply Finset.sum_lt_sum
  · intro A hA
    have hA' : {x, y} ⊆ A := (Finset.mem_filter.mp hA).2
    rw [hf A x (hA' (by simp)), hf A y (hA' (by simp))]
    exact mul_le_mul_of_nonneg_left (hle x y hxy A hA') (hr0 A)
  · refine ⟨{x, y}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_refl _⟩, ?_⟩
    rw [hf _ x (by simp), hf _ y (by simp)]
    exact mul_lt_mul_of_pos_left (hlt x y hxy) hpos

end Choice

/-! ### Ranks in a menu -/

section Rank

variable {X : Type*}

open Classical in
-- The number of alternatives of `A` that `P` ranks above `a`.
private noncomputable def rank (P : StrictTotalOrder X) (A : Finset X) (a : X) : ℕ :=
  (A.filter fun z => P.lt z a).card

open Classical in
private theorem rank_def (P : StrictTotalOrder X) (A : Finset X) (a : X) :
    rank P A a = (A.filter fun z => P.lt z a).card := rfl

private theorem rank_lt_card {P : StrictTotalOrder X} {A : Finset X} {a : X} (ha : a ∈ A) :
    rank P A a < A.card := by
  classical
  rw [rank_def]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨a, ha, P.irrefl a⟩)

private theorem rank_lt_rank {P : StrictTotalOrder X} {A : Finset X} {x y : X} (hx : x ∈ A)
    (hxy : P.lt x y) : rank P A x < rank P A y := by
  classical
  rw [rank_def, rank_def]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, P.trans hz.2 hxy⟩
  · have hmem : x ∈ A.filter (fun z => P.lt z y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← heq] at hmem
    exact P.irrefl x (Finset.mem_filter.mp hmem).2

private theorem rank_injOn {P : StrictTotalOrder X} {A : Finset X} :
    Set.InjOn (rank P A) A := by
  intro a ha b hb hab
  by_contra hne
  rcases P.total hne with h | h
  · exact (rank_lt_rank ha h).ne hab
  · exact (rank_lt_rank hb h).ne hab.symm

-- The ranks of the alternatives of `A` are `0, 1, …, |A| - 1`, each taken once.
private theorem sum_rank {P : StrictTotalOrder X} {A : Finset X} (g : ℕ → ℝ) :
    ∑ a ∈ A, g (rank P A a) = ∑ k ∈ Finset.range A.card, g k := by
  have himage : A.image (rank P A) = Finset.range A.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (rank_lt_card ha)
    · rw [Finset.card_range, Finset.card_image_of_injOn rank_injOn]
  rw [← himage, Finset.sum_image fun a ha b hb h => rank_injOn ha hb h]

-- In the menu of a pair `x P y`, `x` has rank `0` and `y` has rank `1`.
private theorem rank_pair [DecidableEq X] {P : StrictTotalOrder X} {x y : X} (hxy : P.lt x y) :
    rank P {x, y} x = 0 ∧ rank P {x, y} y = 1 := by
  have hne : x ≠ y := fun h => P.irrefl x (h ▸ hxy)
  have h1 := rank_lt_rank (A := {x, y}) (by simp) hxy
  have h2 := rank_lt_card (P := P) (A := {x, y}) (a := y) (by simp)
  rw [Finset.card_pair hne] at h2
  omega

end Rank

/-! ### Tremble models -/

section Trembles

variable {X : Type*}

-- The choice probabilities of the perfect tremble model.
private noncomputable def perfect (P : StrictTotalOrder X) (μ : Finset X → ℝ) (A : Finset X)
    (a : X) : ℝ :=
  if rank P A a = 0 then 1 - μ A else μ A / ((A.card : ℝ) - 1)

-- The choice probabilities of the proper tremble model.
private noncomputable def proper (P : StrictTotalOrder X) (μ : Finset X → ℝ) (A : Finset X)
    (a : X) : ℝ :=
  if rank P A a < A.card - 1 then (1 - μ A) * μ A ^ rank P A a else μ A ^ (A.card - 1)

variable {P : StrictTotalOrder X} {μ : Finset X → ℝ}

-- A menu that contains two distinct alternatives has at least two elements.
private theorem two_le_card {A : Finset X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    2 ≤ A.card := by
  classical
  calc 2 = ({x, y} : Finset X).card := (Finset.card_pair hne).symm
    _ ≤ A.card :=
      Finset.card_le_card (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))

private theorem perfect_nonneg (hμ : ∀ A, 0 ≤ μ A ∧ μ A < 1 / 2) {A : Finset X}
    (hA : 2 ≤ A.card) {a : X} (_ha : a ∈ A) : 0 ≤ perfect P μ A a := by
  obtain ⟨h0, h12⟩ := hμ A
  have h1 : (1 : ℝ) ≤ (A.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ A.card := by exact_mod_cast hA
    linarith
  unfold perfect
  split_ifs
  · linarith
  · exact div_nonneg h0 (by linarith)

private theorem perfect_sum {A : Finset X} (hA : 2 ≤ A.card) : ∑ a ∈ A, perfect P μ A a = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 + 1 := ⟨A.card - 2, by omega⟩
  refine (sum_rank (P := P) (A := A)
    (fun k => if k = 0 then 1 - μ A else μ A / ((A.card : ℝ) - 1))).trans ?_
  rw [hm, Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have hm1 : ((m + 1 + 1 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 := by push_cast; ring
  rw [hm1]
  field_simp
  push_cast
  ring

private theorem perfect_le (hμ : ∀ A, 0 ≤ μ A ∧ μ A < 1 / 2) {A : Finset X} {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : P.lt x y) : perfect P μ A y ≤ perfect P μ A x := by
  have hne : x ≠ y := fun h => P.irrefl x (h ▸ hxy)
  have hcard := two_le_card hx hy hne
  have hr := rank_lt_rank hx hxy
  obtain ⟨h0, h12⟩ := hμ A
  have h1 : (1 : ℝ) ≤ (A.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ A.card := by exact_mod_cast hcard
    linarith
  unfold perfect
  rw [ite_eq_right (by omega : rank P A y ≠ 0)]
  split_ifs
  · have : μ A / ((A.card : ℝ) - 1) ≤ μ A := div_le_self h0 h1
    linarith
  · exact le_rfl

private theorem perfect_lt_pair [DecidableEq X] (hμ : ∀ A, 0 ≤ μ A ∧ μ A < 1 / 2) {x y : X}
    (hxy : P.lt x y) :
    perfect P μ {x, y} y < perfect P μ {x, y} x := by
  have hne : x ≠ y := fun h => P.irrefl x (h ▸ hxy)
  obtain ⟨hx0, hy1⟩ := rank_pair hxy
  obtain ⟨h0, h12⟩ := hμ {x, y}
  unfold perfect
  rw [hx0, hy1, ite_eq_left rfl, ite_eq_right one_ne_zero, Finset.card_pair hne]
  norm_num
  linarith

private theorem proper_nonneg (hμ : ∀ A, 0 ≤ μ A ∧ μ A < 1 / 2) {A : Finset X} {a : X} :
    0 ≤ proper P μ A a := by
  obtain ⟨h0, h12⟩ := hμ A
  unfold proper
  split_ifs
  · exact mul_nonneg (by linarith) (pow_nonneg h0 _)
  · exact pow_nonneg h0 _

private theorem proper_sum {A : Finset X} (hA : 2 ≤ A.card) : ∑ a ∈ A, proper P μ A a = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
  refine (sum_rank (P := P) (A := A)
    (fun k => if k < A.card - 1 then (1 - μ A) * μ A ^ k else μ A ^ (A.card - 1))).trans ?_
  rw [hm, Finset.sum_range_succ, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk), ← Finset.mul_sum,
    mul_neg_geom_sum, ite_eq_right (lt_irrefl m)]
  ring

private theorem proper_le (hμ : ∀ A, 0 ≤ μ A ∧ μ A < 1 / 2) {A : Finset X} {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : P.lt x y) : proper P μ A y ≤ proper P μ A x := by
  have hr := rank_lt_rank hx hxy
  have hy' := rank_lt_card (P := P) hy
  obtain ⟨h0, h12⟩ := hμ A
  have h1μ : μ A ≤ 1 := by linarith
  unfold proper
  rw [ite_eq_left (by omega : rank P A x < A.card - 1)]
  split_ifs with hyc
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1μ hr.le) (by linarith)
  · have hk : rank P A x ≤ A.card - 2 := by omega
    have hcard : A.card - 1 = A.card - 2 + 1 := by omega
    rw [hcard, pow_succ, mul_comm (1 - μ A)]
    exact mul_le_mul (pow_le_pow_of_le_one h0 h1μ hk) (by linarith) h0 (pow_nonneg h0 _)

private theorem proper_lt_pair [DecidableEq X] (hμ : ∀ A, 0 ≤ μ A ∧ μ A < 1 / 2) {x y : X}
    (hxy : P.lt x y) :
    proper P μ {x, y} y < proper P μ {x, y} x := by
  have hne : x ≠ y := fun h => P.irrefl x (h ▸ hxy)
  obtain ⟨hx0, hy1⟩ := rank_pair hxy
  obtain ⟨h0, h12⟩ := hμ {x, y}
  unfold proper
  rw [hx0, hy1, Finset.card_pair hne]
  norm_num
  linarith

end Trembles

/-! ### The models are P-monotone -/

section Main

variable {X : Type*} [Fintype X] [DecidableEq X]

open Classical in
/-- **Random utility models are weakly P-monotone and tremble models are P-monotone.** Let $X$ be
a finite set of alternatives with a strict linear order $P$, where $x \mathrel{P} y$ means that $x$
is preferred to $y$, and let $r$ be a probability distribution on the menus $A \subseteq X$ that
gives probability $0$ to every menu with fewer than two elements. For a menu $A$ and $a \in A$, let
$k_A(a)$ be the number of $z \in A$ with $z \mathrel{P} a$. In each model below, a probability
$\rho_A(a)$ of choosing $a$ from $A$ is given, and the numbers $f(A, a) = r(A)\,\rho_A(a)$, for
menus $A$ and $a \in A$, and $f(A, a) = 0$ for $a \notin A$, form a collection of observations:
frequencies $f(A, a) \ge 0$ of facing $A$ and choosing $a$, with total $1$.

* *Random utility.* Let $u : X \to \mathbb R$ satisfy $u(x) > u(y)$ whenever $x \mathrel{P} y$,
  and for each menu $A$ let $(\varepsilon_A(x))_{x \in A}$ be independent and identically
  distributed real random variables, on one probability space for all menus, each taking every
  single value with probability $0$. Let $\rho_A(a)$ be the probability that
  $u(a) + \varepsilon_A(a) > u(z) + \varepsilon_A(z)$ for all $z \in A$ other than $a$. Then
  $f$ is *weakly $P$-monotone*: whenever $x \mathrel{P} y$,
  $\sum_{A \supseteq \{x, y\}} f(A, y) \le \sum_{A \supseteq \{x, y\}} f(A, x)$.
* *Perfect trembles.* For each menu $A$ let $0 \le \mu_A < \frac12$, and let
  $\rho_A(a) = 1 - \mu_A$ if $k_A(a) = 0$ and $\rho_A(a) = \mu_A/(|A| - 1)$ otherwise. Then $f$ is
  *$P$-monotone*: whenever $x \mathrel{P} y$,
  $\sum_{A \supseteq \{x, y\}} f(A, y) \le \sum_{A \supseteq \{x, y\}} f(A, x)$, with strict
  inequality if $f(\{x, y\}, x) + f(\{x, y\}, y) > 0$.
* *Proper trembles.* For each menu $A$ let $0 \le \mu_A < \frac12$, and let
  $\rho_A(a) = (1 - \mu_A)\,\mu_A^{k_A(a)}$ if $k_A(a) < |A| - 1$ and
  $\rho_A(a) = \mu_A^{|A| - 1}$ otherwise, with $0^0 = 1$. Then $f$ is $P$-monotone.

Source claims: Proposition 1 states that "$f_{\mathrm{RUM}}$, $f_{\mathrm{TM}}$, and
$f_{\mathrm{CCM}}$ satisfy $P$-monotonicity" (p. 1290), where these are the collections generated
by random utility models, tremble models and choice-control models.

Source: [J. Apesteguia and M. A. Ballester, *A Measure of Rationality and Welfare* (Section IV,
pp. 1288–1291, Proposition 1)][apesteguia2015measure], stated there for positive utilities and
for distributions on all menus, here restricted to menus with at least two elements. -/
theorem pMonotone_randomUtility_trembles (P : StrictTotalOrder X) (r : Finset X → ℝ)
    (hr0 : ∀ A, 0 ≤ r A) (hr1 : ∑ A, r A = 1) (hr2 : ∀ A : Finset X, A.card < 2 → r A = 0) :
    (∀ (u : X → ℝ), (∀ x y, P.lt x y → u y < u x) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (pr : Measure Ω) [IsProbabilityMeasure pr]
        (ε : Finset X → X → Ω → ℝ), (∀ A, ∀ x ∈ A, Measurable (ε A x)) →
        (∀ A : Finset X, iIndepFun (fun i : A => ε A i) pr) →
        (∀ A, ∀ x ∈ A, ∀ y ∈ A, IdentDistrib (ε A x) (ε A y) pr pr) →
        (∀ A, ∀ x ∈ A, NullSingletonClass (pr.map (ε A x))) →
        ∃ f : Collection X,
          (∀ A, ∀ a ∈ A, f.freq A a =
            r A * (pr {ω | ∀ z ∈ A, z ≠ a → u z + ε A z ω < u a + ε A a ω}).toReal) ∧
          ∀ x y, P.lt x y →
            ∑ A ∈ Finset.univ.filter (fun A => {x, y} ⊆ A), f.freq A y ≤
              ∑ A ∈ Finset.univ.filter (fun A => {x, y} ⊆ A), f.freq A x) ∧
    (∀ μ : Finset X → ℝ, (∀ A, 0 ≤ μ A ∧ μ A < 1 / 2) →
      ∃ f : Collection X,
        (∀ A, ∀ a ∈ A, f.freq A a = r A *
          if (A.filter fun z => P.lt z a).card = 0 then 1 - μ A
          else μ A / ((A.card : ℝ) - 1)) ∧
        f.IsPMonotone P) ∧
    (∀ μ : Finset X → ℝ, (∀ A, 0 ≤ μ A ∧ μ A < 1 / 2) →
      ∃ f : Collection X,
        (∀ A, ∀ a ∈ A, f.freq A a = r A *
          if (A.filter fun z => P.lt z a).card < A.card - 1 then
            (1 - μ A) * μ A ^ (A.filter fun z => P.lt z a).card
          else μ A ^ (A.card - 1)) ∧
        f.IsPMonotone P) := by
  refine ⟨fun u hu Ω _ pr _ ε hm hind hid hna => ?_, fun μ hμ => ?_, fun μ hμ => ?_⟩
  · obtain ⟨f, hf⟩ := exists_collection r hr0 hr1 hr2
      (fun A a => (pr {ω | ∀ z ∈ A, z ≠ a → u z + ε A z ω < u a + ε A a ω}).toReal)
      (fun _ _ _ _ => ENNReal.toReal_nonneg)
      (fun A hA => sum_win_eq_one u ε hm hind hna A (Finset.card_pos.mp (by omega)))
    exact ⟨f, hf, fun x y hxy => sum_freq_le_of_le hr0 hf fun A hA =>
      win_le u ε hm hind hid A (hA (by simp)) (hA (by simp)) (hu x y hxy)⟩
  · obtain ⟨f, hf⟩ := exists_collection r hr0 hr1 hr2 (perfect P μ)
      (fun _ hA _ ha => perfect_nonneg hμ hA ha) (fun _ hA => perfect_sum hA)
    exact ⟨f, hf, isPMonotone_of_le_of_lt hr0 (fun _ hA => perfect_sum hA) hf
      (fun _ _ hxy _ hA => perfect_le hμ (hA (by simp)) (hA (by simp)) hxy)
      (fun _ _ hxy => perfect_lt_pair hμ hxy)⟩
  · obtain ⟨f, hf⟩ := exists_collection r hr0 hr1 hr2 (proper P μ)
      (fun _ _ _ _ => proper_nonneg hμ) (fun _ hA => proper_sum hA)
    exact ⟨f, hf, isPMonotone_of_le_of_lt hr0 (fun _ hA => proper_sum hA) hf
      (fun _ _ hxy _ hA => proper_le hμ (hA (by simp)) (hA (by simp)) hxy)
      (fun _ _ hxy => proper_lt_pair hμ hxy)⟩

end Main

end MathlibExt.Economics.Preference.SwapsIndex
