/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Rotations of the circle have Kolmogorov–Sinai entropy zero

This file proves `ksEntropy_addCircle_rotation_eq_zero`: for irrational `α`, the rotation
`x ↦ x + α` of the circle `ℝ / ℤ` (`AddCircle (1 : ℝ)`) with its Haar probability measure
`AddCircle.haarAddCircle` has Kolmogorov–Sinai entropy `0` (O. Sarig, *Lecture Notes on Ergodic
Theory*, Proposition 4.7).

Sarig derives this from the generator theorem. The proof here is direct and does not use the
irrationality of `α`: it shows `h(T, ξ) = 0` for the rotation `T` and every finite measurable
partition `ξ`, writing `H` for `partitionEntropy` and `ξⁿ` for `iterateJoin T ξ n`.

* Entropy inequalities for finite partitions: `H(ξ ∨ η ∨ ζ) + H(η) ≤ H(ξ ∨ η) + H(η ∨ ζ)` (from
  the concavity of `Real.negMulLog`), hence `H(ξⁿ) ≤ H(ηⁿ) + n (H(ξ ∨ η) - H(η))` for a
  measure-preserving `T`, and a Fano-type bound on `H(ξ ∨ η) - H(η)` when each atom of `ξ`
  nearly coincides with an atom of `η`.
* A set of the circle has finitely many cut points `Θ` if membership of `x ∈ (0, 1]` depends only
  on which points of `Θ` lie below `x`. Such sets form a ring generating the Borel σ-algebra,
  so they approximate every measurable set; the preimage under a rotation of a set with cut
  points `Θ` has at most `2 |Θ| + 1` cut points.
* If every atom of a partition `η` into disjoint sets has its cut points in `Θ`, then `ηⁿ` has at
  most `(2 |Θ| + 1) n + 1` nonempty atoms, so `H(ηⁿ) ≤ log ((2 |Θ| + 1) n + 1)`. Approximating
  `ξ` by such an `η` with `H(ξ ∨ η) - H(η) < ε` gives `h(T, ξ) ≤ ε`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (2023), Proposition 4.7.
-/

@[expose] public section

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory Filter Topology Finset
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open scoped ENNReal

section Circle

local notation "𝕋" => AddCircle (1 : ℝ)

/-- A set `B` of the circle is determined by the finite set of cut points `Θ` if membership of
`x ∈ (0, 1]` in `B` depends only on which points of `Θ` lie below `x`. -/
private def CutDet (Θ : Finset ℝ) (B : Set 𝕋) : Prop :=
  ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, (∀ t ∈ Θ, t < x ↔ t < y) →
    (x : 𝕋) ∈ B → (y : 𝕋) ∈ B

private lemma CutDet.mono {Θ Θ' : Finset ℝ} {B : Set 𝕋} (h : CutDet Θ B) (hΘ : Θ ⊆ Θ') :
    CutDet Θ' B := fun x hx y hy hxy => h x hx y hy fun t ht => hxy t (hΘ ht)

private lemma CutDet.compl {Θ : Finset ℝ} {B : Set 𝕋} (h : CutDet Θ B) : CutDet Θ Bᶜ :=
  fun x hx y hy hxy hxB hyB => hxB (h y hy x hx (fun t ht => (hxy t ht).symm) hyB)

private lemma CutDet.inter {Θ : Finset ℝ} {B C : Set 𝕋} (hB : CutDet Θ B) (hC : CutDet Θ C) :
    CutDet Θ (B ∩ C) :=
  fun x hx y hy hxy h => ⟨hB x hx y hy hxy h.1, hC x hx y hy hxy h.2⟩

private lemma CutDet.union {Θ : Finset ℝ} {B C : Set 𝕋} (hB : CutDet Θ B) (hC : CutDet Θ C) :
    CutDet Θ (B ∪ C) :=
  fun x hx y hy hxy h => h.elim (fun h => Or.inl (hB x hx y hy hxy h))
    (fun h => Or.inr (hC x hx y hy hxy h))

private lemma CutDet.iInter {Θ : Finset ℝ} {ι : Sort*} {B : ι → Set 𝕋}
    (hB : ∀ i, CutDet Θ (B i)) : CutDet Θ (⋂ i, B i) :=
  fun x hx y hy hxy h => Set.mem_iInter.2 fun i => hB i x hx y hy hxy (Set.mem_iInter.1 h i)

private lemma cutDet_empty : CutDet ∅ (∅ : Set 𝕋) := fun _ _ _ _ _ h => h

private lemma cutDet_univ : CutDet ∅ (Set.univ : Set 𝕋) := fun _ _ _ _ _ _ => trivial

/-- The cut points of the preimage of a set under the rotation by `β`. -/
private noncomputable def rotCuts (β : ℝ) (Θ : Finset ℝ) : Finset ℝ :=
  insert (1 - Int.fract β) (Θ.image (· - Int.fract β) ∪ Θ.image (· + (1 - Int.fract β)))

private lemma card_rotCuts_le (β : ℝ) (Θ : Finset ℝ) :
    (rotCuts β Θ).card ≤ 2 * Θ.card + 1 := by
  unfold rotCuts
  refine (card_insert_le _ _).trans ?_
  have := card_union_le (Θ.image (· - Int.fract β)) (Θ.image (· + (1 - Int.fract β)))
  have h1 := card_image_le (s := Θ) (f := (· - Int.fract β))
  have h2 := card_image_le (s := Θ) (f := (· + (1 - Int.fract β)))
  omega

private lemma coe_add_eq_coe_add_fract (x β : ℝ) :
    ((x + β : ℝ) : 𝕋) = ((x + Int.fract β : ℝ) : 𝕋) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-⌊β⌋, ?_⟩
  simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
  rw [Int.fract]
  ring

private lemma coe_sub_one (x : ℝ) : ((x - 1 : ℝ) : 𝕋) = (x : 𝕋) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨1, by simp⟩

private lemma CutDet.preimage_add {Θ : Finset ℝ} {B : Set 𝕋} (h : CutDet Θ B) (β : ℝ) :
    CutDet (rotCuts β Θ) ((· + (β : 𝕋)) ⁻¹' B) := by
  intro x hx y hy hxy hxB
  set c := Int.fract β with hc
  have hc0 : 0 ≤ c := Int.fract_nonneg β
  have hc1 : c < 1 := Int.fract_lt_one β
  rw [Set.mem_preimage, ← AddCircle.coe_add, coe_add_eq_coe_add_fract] at hxB ⊢
  have hcut := hxy (1 - c) (mem_insert_self _ _)
  have hsub : ∀ t ∈ Θ, t - c < x ↔ t - c < y := fun t ht =>
    hxy _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ ht)))
  have hadd : ∀ t ∈ Θ, t + (1 - c) < x ↔ t + (1 - c) < y := fun t ht =>
    hxy _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (· + (1 - c)) ht)))
  by_cases hx1 : 1 - c < x
  · have hy1 : 1 - c < y := hcut.1 hx1
    rw [← coe_sub_one] at hxB ⊢
    refine h (x + c - 1) ⟨by linarith, by linarith [hx.2]⟩ (y + c - 1)
      ⟨by linarith, by linarith [hy.2]⟩ (fun t ht => ?_) hxB
    have := hadd t ht
    constructor <;> intro h' <;> [linarith [this.1 (by linarith)];
      linarith [this.2 (by linarith)]]
  · have hy1 : ¬ 1 - c < y := fun h' => hx1 (hcut.2 h')
    refine h (x + c) ⟨by linarith [hx.1], by linarith⟩ (y + c) ⟨by linarith [hy.1], by linarith⟩
      (fun t ht => ?_) hxB
    have := hsub t ht
    constructor <;> intro h' <;> [linarith [this.1 (by linarith)];
      linarith [this.2 (by linarith)]]

private lemma exists_rep (z : 𝕋) : ∃ x ∈ Set.Ioc (0 : ℝ) 1, (x : 𝕋) = z := by
  refine ⟨AddCircle.equivIoc 1 0 z, ?_, AddCircle.coe_equivIoc⟩
  simpa using (AddCircle.equivIoc 1 0 z).2

private lemma card_le_of_nonempty {W : Type*} {F : W → Set 𝕋}
    (hdisj : Pairwise fun w w' => Disjoint (F w) (F w')) {Θ : Finset ℝ}
    (hF : ∀ w, CutDet Θ (F w)) (S : Finset W) (hS : ∀ w ∈ S, (F w).Nonempty) :
    S.card ≤ Θ.card + 1 := by
  have key : ∀ x y : ℝ, (Θ.filter (· < x)).card = (Θ.filter (· < y)).card →
      ∀ t ∈ Θ, t < x ↔ t < y := by
    intro x y hxy
    wlog h : x ≤ y generalizing x y
    · exact fun t ht => (this y x hxy.symm (le_of_not_ge h) t ht).symm
    have hsub : Θ.filter (· < x) ⊆ Θ.filter (· < y) := fun t ht => by
      simp only [mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2.trans_le h⟩
    have heq := eq_of_subset_of_card_le hsub hxy.ge
    intro t ht
    have := congrArg (t ∈ ·) heq
    simpa [ht] using this
  have hrep : ∀ w, ∃ x ∈ Set.Ioc (0 : ℝ) 1, (F w).Nonempty → (x : 𝕋) ∈ F w := by
    intro w
    by_cases hw : (F w).Nonempty
    · obtain ⟨z, hz⟩ := hw
      obtain ⟨x, hx, rfl⟩ := exists_rep z
      exact ⟨x, hx, fun _ => hz⟩
    · exact ⟨1, ⟨one_pos, le_rfl⟩, fun h => absurd h hw⟩
  choose x hx hxF using hrep
  calc S.card
      ≤ (range (Θ.card + 1)).card := by
        refine card_le_card_of_injOn (fun w => (Θ.filter (· < x w)).card) (fun w _ => ?_) ?_
        · simpa using Nat.lt_succ_of_le (card_filter_le _ _)
        · intro w hw w' hw' hww'
          by_contra hne
          have h1 := hF w (x w) (hx w) (x w') (hx w') (key _ _ hww') (hxF w (hS w hw))
          exact Set.disjoint_left.1 (hdisj hne) h1 (hxF w' (hS w' hw'))
    _ = Θ.card + 1 := card_range _

private lemma generateFrom_cutDet :
    (inferInstance : MeasurableSpace 𝕋) =
      MeasurableSpace.generateFrom {B | MeasurableSet B ∧ ∃ Θ, CutDet Θ B} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B hB => hB.1)
  set e := AddCircle.measurableEquivIoc 1 0
  set f : 𝕋 → ℝ := fun z => (e z : ℝ)
  have hfm : Measurable f := measurable_subtype_coe.comp e.measurable
  have hfinj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hf_coe : ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = x := fun x hx =>
    AddCircle.equivIoc_coe_of_mem (by simpa using hx)
  have hf : Measurable[MeasurableSpace.generateFrom
      {B | MeasurableSet B ∧ ∃ Θ, CutDet Θ B}] f := by
    refine measurable_of_Iic fun a => MeasurableSpace.measurableSet_generateFrom
      ⟨hfm measurableSet_Iic, {a}, ?_⟩
    intro x hx y hy hxy hxB
    simp only [Set.mem_preimage, Set.mem_Iic, hf_coe x hx, hf_coe y hy] at hxB ⊢
    have := hxy a (mem_singleton_self a)
    by_contra h
    push Not at h
    exact absurd (this.2 h) (not_lt.2 hxB)
  intro A hA
  have hS : MeasurableSet (f '' A) := by
    have : f '' A = Subtype.val '' (e '' A) := by rw [Set.image_image]
    rw [this]
    exact measurableSet_Ioc.subtype_image (e.measurableSet_image.2 hA)
  have := hf hS
  rwa [Set.preimage_image_eq A hfinj] at this

private lemma exists_cutDet_approx {A : Set 𝕋} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B, MeasurableSet B ∧ (∃ Θ, CutDet Θ B) ∧
      (AddCircle.haarAddCircle : Measure 𝕋) (symmDiff B A) < ε := by
  have hC : IsSetRing {B : Set 𝕋 | MeasurableSet B ∧ ∃ Θ, CutDet Θ B} :=
    { empty_mem := ⟨MeasurableSet.empty, ∅, cutDet_empty⟩
      union_mem := fun s t ⟨hs, Θ, h⟩ ⟨ht, Θ', h'⟩ => ⟨hs.union ht, Θ ∪ Θ',
        (h.mono subset_union_left).union (h'.mono subset_union_right)⟩
      sdiff_mem := fun s t ⟨hs, Θ, h⟩ ⟨ht, Θ', h'⟩ => ⟨hs.diff ht, Θ ∪ Θ',
        (h.mono subset_union_left).inter (h'.mono subset_union_right).compl⟩ }
  obtain ⟨B, ⟨hB, hΘ⟩, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := (AddCircle.haarAddCircle : Measure 𝕋)) hC
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 ⟨MeasurableSet.univ, ∅, cutDet_univ⟩, by simp⟩
    generateFrom_cutDet hA hε
  exact ⟨B, hB, hΘ, hlt⟩

end Circle

section Rotation

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The refinements of a partition into sets with finitely many cut points under a rotation have
entropy growing at most logarithmically. -/
private lemma partitionEntropy_iterateJoin_rotation_le {K : Type*} [Fintype K]
    {η : K → Set 𝕋} (hη : IsMeasurablePartition AddCircle.haarAddCircle η)
    (hdisj : Pairwise fun j j' => Disjoint (η j) (η j')) {Θ : Finset ℝ}
    (hΘ : ∀ j, CutDet Θ (η j)) (α : ℝ) (n : ℕ) :
    partitionEntropy AddCircle.haarAddCircle (iterateJoin (fun x => x + (α : 𝕋)) η n) ≤
      Real.log ((2 * Θ.card + 1) * n + 1) := by
  classical
  have hT : MeasurePreserving (fun x => x + (α : 𝕋)) AddCircle.haarAddCircle
      AddCircle.haarAddCircle := measurePreserving_add_right _ _
  set Θn := (range n).biUnion fun k => rotCuts (k * α) Θ with hΘn
  have hiter : ∀ k : ℕ, (fun x => x + (α : 𝕋))^[k] = fun x => x + ((k * α : ℝ) : 𝕋) :=
    fun k => by
      rw [add_right_iterate, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have hcut : ∀ w, CutDet Θn (iterateJoin (fun x => x + (α : 𝕋)) η n w) := fun w => by
    refine CutDet.iInter fun k => ?_
    rw [hiter]
    exact ((hΘ _).preimage_add _).mono
      (subset_biUnion_of_mem (fun k : ℕ => rotCuts (k * α) Θ) (mem_range.2 k.2))
  have hdisjn := iterateJoin_pairwise_disjoint (T := fun x => x + (α : 𝕋)) hdisj n
  set S := univ.filter fun w => (AddCircle.haarAddCircle : Measure 𝕋)
    (iterateJoin (fun x => x + (α : 𝕋)) η n w) ≠ 0
  have hS := card_le_of_nonempty hdisjn hcut S fun w hw =>
    nonempty_of_measure_ne_zero (mem_filter.1 hw).2
  have hΘn : Θn.card ≤ n * (2 * Θ.card + 1) := by
    refine (card_biUnion_le).trans ?_
    simpa using sum_le_card_nsmul (range n) (fun k => (rotCuts (k * α) Θ).card) _
      fun k _ => card_rotCuts_le _ _
  have hle : (S.card : ℝ) ≤ (2 * Θ.card + 1) * n + 1 := by
    have : S.card ≤ (2 * Θ.card + 1) * n + 1 := by
      have := hS.trans (Nat.add_le_add_right hΘn 1)
      linarith
    exact_mod_cast this
  refine (partitionEntropy_le_log_card (isMeasurablePartition_iterateJoin hT hη n) S
    fun w hw => mem_filter.2 ⟨mem_univ _, hw⟩).trans ?_
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have : (0 : ℝ) ≤ (2 * Θ.card + 1) * n := by positivity
    exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log (by exact_mod_cast hpos) hle

end Rotation

private lemma entropyRel_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} {ι : Type*} [Fintype ι] {ξ : ι → Set Ω} {C c : ℝ}
    (hC : 0 < C)
    (h : ∀ n : ℕ, partitionEntropy μ (iterateJoin T ξ n) ≤ Real.log (C * n + 1) + n * c) :
    entropyRel μ T ξ ≤ ENNReal.ofReal c := by
  have hlim : Tendsto (fun n : ℕ => Real.log (C * n + 1) / n + c) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n : ℕ => (C * n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop hC)
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop (1 / C) (-1 / C) 1
      (by positivity)).comp h1
    have h3 : Tendsto (fun n : ℕ => Real.log (C * n + 1) / n) atTop (𝓝 0) := by
      refine h2.congr' (Eventually.of_forall fun n => ?_)
      simp only [Function.comp_apply, pow_one]
      congr 1
      field_simp
      ring
    simpa using h3.add_const c
  unfold entropyRel
  calc limsup (fun n : ℕ => ENNReal.ofReal (partitionEntropy μ (iterateJoin T ξ n) / n)) atTop
      ≤ limsup (fun n : ℕ => ENNReal.ofReal (Real.log (C * n + 1) / n + c)) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        refine ENNReal.ofReal_le_ofReal ?_
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
        linarith [h n, mul_comm (n : ℝ) c]
    _ = ENNReal.ofReal c := (ENNReal.tendsto_ofReal hlim).limsup_eq

section Approximation

local notation "𝕋" => AddCircle (1 : ℝ)

/-- Every finite measurable partition of the circle is approximated, in conditional entropy, by
a partition into sets with finitely many cut points. -/
private lemma exists_cutDet_partition {r : ℕ} {ξ : Fin r → Set 𝕋}
    (hξ : IsMeasurablePartition (AddCircle.haarAddCircle : Measure 𝕋) ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Θ : Finset ℝ) (η : (Fin r → Bool) → Set 𝕋),
      IsMeasurablePartition AddCircle.haarAddCircle η ∧
      (Pairwise fun s s' => Disjoint (η s) (η s')) ∧ (∀ s, CutDet Θ (η s)) ∧
      partitionEntropy AddCircle.haarAddCircle
          (fun p : Fin r × (Fin r → Bool) => ξ p.1 ∩ η p.2) -
        partitionEntropy AddCircle.haarAddCircle η < ε := by
  classical
  let C : Set (Set 𝕋) := {B | ∃ Θ, CutDet Θ B}
  obtain ⟨B, hBC, hη, hdisj, hlt⟩ := exists_signaturePartition_of_approx hξ C
    (fun i δ hδ => by
      obtain ⟨B, hB, hcut, hlt⟩ := exists_cutDet_approx (hξ.measurableSet i)
        (ENNReal.ofReal_pos.2 hδ)
      exact ⟨B, hcut, hB, hlt⟩) hε
  have hcut : ∀ i, ∃ Θ, CutDet Θ (B i) := hBC
  choose Θs hΘs using hcut
  let Θ := univ.biUnion Θs
  let η : (Fin r → Bool) → Set 𝕋 := fun s => ⋂ i, if s i then B i else (B i)ᶜ
  refine ⟨Θ, η, hη, hdisj, ?_, hlt⟩
  intro s
  apply CutDet.iInter
  intro i
  have h := (hΘs i).mono (subset_biUnion_of_mem Θs (mem_univ i))
  split_ifs
  · exact h
  · exact h.compl

end Approximation

-- The argument applies to every rotation: the irrationality of `α` is not needed.
set_option linter.unusedVariables false in
/-- **The irrational rotation has entropy zero.** For irrational `α`, the rotation
`x ↦ x + α` of the circle `ℝ / ℤ` has Kolmogorov–Sinai entropy `0` with respect to the Haar
probability measure `AddCircle.haarAddCircle`, which on `ℝ / ℤ` is the Lebesgue measure `volume`
(O. Sarig, *Lecture Notes on Ergodic Theory*, Proposition 4.7). -/
public theorem ksEntropy_addCircle_rotation_eq_zero {α : ℝ} (hα : Irrational α) :
    ksEntropy (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
      (fun x => x + (α : AddCircle (1 : ℝ))) = 0 := by
  have hT : MeasurePreserving (fun x => x + (α : AddCircle (1 : ℝ))) AddCircle.haarAddCircle
      AddCircle.haarAddCircle := measurePreserving_add_right _ _
  refine le_antisymm (iSup_le fun r => iSup_le fun ξ => iSup_le fun hξ => ?_) bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨Θ, η, hη, hdisj, hcut, hlt⟩ :=
    exists_cutDet_partition hξ (ε := ε) (by exact_mod_cast hε)
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine entropyRel_le_ofReal (C := 2 * Θ.card + 1) (by positivity) fun n => ?_
  have h1 := partitionEntropy_iterateJoin_le hT hξ hη n
  have h2 := partitionEntropy_iterateJoin_rotation_le hη hdisj hcut α n
  have h3 := mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg (α := ℝ) n)
  linarith

end MathlibExt.Dynamics.KolmogorovSinaiWanted
