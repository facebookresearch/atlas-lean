/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sampling.MonteCarlo
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Importance-weighted risk under covariate shift
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Cslib.MachineLearning.Sampling

/-- **Importance-weighted risk under covariate shift.** Let `PX` and `QX` be source and
target probability laws on real feature vectors, with finite nonnegative density versions
`pX` and `qX` relative to Lebesgue measure. Let `κP` and `κQ` be their conditional binary
label laws, so the joint laws are `PX ⊗ₘ κP` and `QX ⊗ₘ κQ`. Assume `QX ≪ PX` and that
the conditional laws agree `QX`-almost everywhere. For a fixed measurable predictor `f`,
suppose the composed loss `ℓ(x, y, f(x))` is measurable, nonnegative, and integrable under
the target joint law. Its target mean equals its source mean weighted by `qX(x) / pX(x)`.

The labels `Fin 2` represent `{0, 1}`. Nonnegative real densities are finite versions of
the densities; changes on Lebesgue-null sets do not change either feature law. Division
in `ℝ≥0` gives a finite weight and sets it to zero where `pX = 0`, a source-null set.
Absolute continuity ensures that no target mass is lost there. This is a population
identity, using the change of measure in `integral_weight_mul`.

Sources: Berkeley STAT 260, Lecture 20, Assumption 1.1 and §1.1, equations (3), (5)–(7),
<https://www.stat.berkeley.edu/~jsteinhardt/stat260/notes/lect20.pdf>;
M. Sugiyama, M. Krauledat and K.-R. Müller, *Covariate Shift Adaptation by Importance
Weighted Cross Validation*, JMLR 8 (2007), §2.1, equations (1)–(3), and §3, proof of Lemma 1,
<https://www.jmlr.org/papers/volume8/sugiyama07a/sugiyama07a.pdf>. -/
theorem_wanted integral_loss_eq_integral_density_ratio_mul {d : ℕ}
    {Prediction : Type*} [MeasurableSpace Prediction]
    (PX QX : Measure (Fin d → ℝ)) [IsProbabilityMeasure PX] [IsProbabilityMeasure QX]
    (pX qX : (Fin d → ℝ) → ℝ≥0) (hpX : Measurable pX) (hqX : Measurable qX)
    (hPX : PX = volume.withDensity (fun x ↦ (pX x : ℝ≥0∞)))
    (hQX : QX = volume.withDensity (fun x ↦ (qX x : ℝ≥0∞)))
    (hac : QX ≪ PX) (κP κQ : Kernel (Fin d → ℝ) (Fin 2))
    [IsMarkovKernel κP] [IsMarkovKernel κQ] (hcov : κP =ᵐ[QX] κQ)
    (f : (Fin d → ℝ) → Prediction) (hf : Measurable f)
    (ℓ : (Fin d → ℝ) → Fin 2 → Prediction → ℝ)
    (hL : Measurable (fun z : (Fin d → ℝ) × Fin 2 ↦ ℓ z.1 z.2 (f z.1)))
    (hL0 : ∀ z : (Fin d → ℝ) × Fin 2, 0 ≤ ℓ z.1 z.2 (f z.1))
    (hLfinite : Integrable (fun z ↦ ℓ z.1 z.2 (f z.1)) (QX ⊗ₘ κQ)) :
    ∫ z, ℓ z.1 z.2 (f z.1) ∂(QX ⊗ₘ κQ) =
      ∫ z, ((qX z.1 / pX z.1 : ℝ≥0) : ℝ) * ℓ z.1 z.2 (f z.1) ∂(PX ⊗ₘ κP)

end Cslib.MachineLearning.Sampling
