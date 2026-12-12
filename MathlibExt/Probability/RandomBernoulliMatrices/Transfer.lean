/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.RandomBernoulliMatrices.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# From independent two-point random variables to the finite model

If `X i` (`i : ι`, finite and nonempty) are independent and each has law
`bernoulliMeasure x y p` with `x ≠ y`, then for **every** set `S ⊆ ι → ℝ`, measurable or not,
`P.real {ω | X · ω ∈ S}` is the weighted count `bernProb p {v | (if v i then x else y) ∈ S}`.
The proof splits `S` into its finitely many points of `{x, y}^ι` (each a finite intersection
of preimages of singletons, whose measure factors by independence) and a null remainder.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A random variable with a probability law lives on a probability space. -/
theorem isProbabilityMeasure_of_hasLaw {X : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : HasLaw X μ P) : IsProbabilityMeasure P :=
  h.isProbabilityMeasure

/-- The two-point law `bernoulliMeasure x y p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliMeasure (x y : ℝ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliMeasure x y p) :=
  inferInstance

/-- **Transfer to the finite model.** If the random variables `X i` (`i : ι`) are independent
and each has the two-point law `bernoulliMeasure x y p` with `x ≠ y`, then for every set `S`,
measurable or not, the probability that `(X i ω)ᵢ ∈ S` is the `bernProb p`-probability of the
Boolean vectors `v` whose point `(if v i then x else y)ᵢ` lies in `S`. -/
theorem measureReal_eq_bernProb {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {x y : ℝ} (hxy : x ≠ y) {p : unitInterval}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (bernoulliMeasure x y p) P)
    (S : Set (ι → ℝ)) :
    P.real {ω | (fun i => X i ω) ∈ S} =
      bernProb (p : ℝ) {v | (fun i => if v i then x else y) ∈ S} := by
  classical
  set pt : (ι → Bool) → ι → ℝ := fun v i => if v i then x else y with hpt
  have hinj : Function.Injective pt := by
    intro v w h
    funext i
    have := congrFun h i
    simp only [hpt] at this
    cases hv : v i <;> cases hw : w i <;> rw [hv, hw] at this <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at this
    · exact absurd this.symm hxy
    · exact absurd this hxy
  set T : Finset (ι → Bool) := Finset.univ.filter (fun v => pt v ∈ S) with hT
  set F : Finset (ι → ℝ) := T.image pt with hF
  set μ := bernoulliMeasure x y p
  have hY : HasLaw (fun ω i => X i ω) (Measure.pi fun _ : ι => μ) P := hindep.hasLaw_pi hlaw
  -- almost surely every coordinate is `x` or `y`
  have hae : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ ({x, y} : Set ℝ) := by
    rw [ae_all_iff]
    intro i
    have hs : MeasurableSet {r : ℝ | r ∉ ({x, y} : Set ℝ)} :=
      (MeasurableSet.insert (measurableSet_singleton y) x).compl
    rw [ae_iff]
    rw [(hlaw i).measure_eq (p := fun r => r ∉ ({x, y} : Set ℝ)) hs]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p hs (by simp) (by simp)
  have step1 : P.real {ω | (fun i => X i ω) ∈ S} =
      P.real {ω | (fun i => X i ω) ∈ (F : Set (ι → ℝ))} := by
    apply measureReal_congr
    filter_upwards [hae] with ω hω
    have hωpt : (fun i => X i ω) = pt (fun i => decide (X i ω = x)) := by
      funext i
      rcases hω i with h | h
      · simp [hpt, h]
      · simp only [Set.mem_singleton_iff] at h
        simp [hpt, h, hxy.symm]
    change ((fun i => X i ω) ∈ S) ↔ ((fun i => X i ω) ∈ (F : Set (ι → ℝ)))
    rw [hωpt]
    simp [hF, hT, hinj.eq_iff]
  have step2 : P.real {ω | (fun i => X i ω) ∈ (F : Set (ι → ℝ))} =
      (Measure.pi fun _ : ι => μ).real (F : Set (ι → ℝ)) :=
    hY.measureReal_eq (p := fun f => f ∈ (F : Set (ι → ℝ))) F.measurableSet
  have hμ : ∀ v : ι → Bool, ∀ i, μ.real {pt v i} = if v i then (p : ℝ) else 1 - p := by
    intro v i
    cases hv : v i
    · simp only [hpt, hv]
      simp [μ, bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton y) hxy]
    · simp only [hpt, hv]
      simp [μ, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton x) rfl
        hxy.symm]
  have hsing : ∀ v, (Measure.pi fun _ : ι => μ).real {pt v} = wWeight (fun _ => (p : ℝ)) v := by
    intro v
    rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    unfold wWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hμ v i, measureReal_def]
  rw [step1, step2, ← sum_measureReal_singleton, hF, Finset.sum_image (fun a _ b _ h => hinj h)]
  simp only [hsing, bernProb, wProb, hT]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [Set.indicator_apply, hpt]

/-- **Transfer to the finite model** for a random `m × n` matrix: if the entries of `B` are
independent and each has law `bernoulliMeasure 1 0 p`, then for every set `S` of matrices,
measurable or not, `P(B ∈ S)` is the `bernProb p`-probability that `boolMat b ∈ S`. -/
theorem measureReal_matrix_eq_bernProb {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {B : Ω → Matrix (Fin m) (Fin n) ℝ} {p : unitInterval}
    (hindep : iIndepFun (fun x : Fin m × Fin n ↦ (B · x.1 x.2)) P)
    (hlaw : ∀ i j, HasLaw (B · i j) (bernoulliMeasure 1 0 p) P)
    (S : Set (Matrix (Fin m) (Fin n) ℝ)) :
    P.real {ω | B ω ∈ S} = bernProb (p : ℝ) {b | boolMat b ∈ S} := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
  exact measureReal_eq_bernProb (X := fun x : Fin m × Fin n ↦ (B · x.1 x.2)) one_ne_zero hindep
    (fun x => hlaw x.1 x.2) {f | Matrix.of (fun i j => f (i, j)) ∈ S}

/-- An affine image of a two-point law is a two-point law: if `X` has law
`bernoulliMeasure x y p`, then `a * X + c` has law `bernoulliMeasure (a * x + c) (a * y + c) p`. -/
theorem HasLaw.affine_bernoulli {X : Ω → ℝ} {x y : ℝ} {p : unitInterval}
    (h : HasLaw X (bernoulliMeasure x y p) P) (a c : ℝ) :
    HasLaw (fun ω => a * X ω + c) (bernoulliMeasure (a * x + c) (a * y + c) p) P := by
  have hf : Measurable fun r : ℝ => a * r + c := by fun_prop
  have hY : HasLaw (fun r : ℝ => a * r + c) (bernoulliMeasure (a * x + c) (a * y + c) p)
      (bernoulliMeasure x y p) :=
    ⟨hf.aemeasurable, map_bernoulliMeasure' x y hf p⟩
  exact hY.fun_comp h

end MathlibExt.Probability.RandomBernoulliMatrices
