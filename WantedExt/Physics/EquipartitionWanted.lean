/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Equipartition for a quadratic degree of freedom -/

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace WantedExt.Physics

/-- Classical equipartition in the canonical ensemble at temperature `T > 0`, with Boltzmann
constant `kB > 0` and inverse temperature `β = 1 / (kB * T)`. Let `K : ℝᵈ → ℝ` be measurable,
with integrable Boltzmann weight and strictly positive partition integral. All base measures
are Lebesgue measure; `Measure.tilted volume (-β * H)` is the canonical measure with density
`exp (-β * H) / Z`, where `Z = ∫ exp (-β * H)`.

For every `a > 0`, the energy `H(q,z) = a * q² + K(z)` has a finite positive partition function.
Its canonical measure is a probability measure, `q` is independent of `z`, and `q` has the
Gaussian law with mean zero and variance `1 / (2 * a * β)`. Its quadratic energy is integrable
and has expectation `1 / (2 * β) = kB * T / 2`.

More generally, for every real symmetric positive-definite `n × n` matrix `A`, the energy
`H(q,z) = qᵀ A q + K(z)` has a finite positive partition function and a canonical probability
measure, and the quadratic energy is integrable with expectation `n / (2 * β) = n * kB * T / 2`.
`Matrix.PosDef` includes symmetry over the reals. Integrability is required of `exp (-β * K)`,
rather than of `K` itself, to express the finite partition-integral condition.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §§39-4, 40-6 and 41-1,
https://www.feynmanlectures.caltech.edu/I_39.html,
https://www.feynmanlectures.caltech.edu/I_40.html,
https://www.feynmanlectures.caltech.edu/I_41.html;
R. Fitzpatrick, *Thermodynamics and Statistical Mechanics*, Ch. 7, "Equipartition Theorem",
Eqs. (7.124)–(7.135), https://farside.ph.utexas.edu/teaching/sm1/Thermalhtml/node82.html;
California Institute of Technology, *Physics 127a*, Lecture 7, "Canonical Ensemble – Simple
Examples", Eqs. (2)–(7), http://crossgroup.caltech.edu/Ph127/a/Lecture_7.pdf;
R. C. Tolman, *The Principles of Statistical Mechanics* (Oxford University Press, 1938), §35,
"The general principle of equipartition", Eqs. (35.5)–(35.6), pp. 95–97 (the general principle
`⟨q_i ∂ε/∂q_i⟩ = kT`, which covers energies with cross terms). -/
public theorem_wanted equipartition_quadratic {kB T β : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = 1 / (kB * T)) (d : ℕ) (K : (Fin d → ℝ) → ℝ) (hK : Measurable K)
    (hKint : Integrable (fun z => Real.exp (-β * K z)))
    (hKpos : 0 < ∫ z, Real.exp (-β * K z)) :
    (∀ (a : ℝ), 0 < a →
      let H : ℝ × (Fin d → ℝ) → ℝ := fun x => a * x.1 ^ 2 + K x.2
      let Z : ℝ := ∫ x, Real.exp (-β * H x)
      let P : Measure (ℝ × (Fin d → ℝ)) := volume.tilted (fun x => -β * H x)
      Integrable (fun x => Real.exp (-β * H x)) ∧ 0 < Z ∧
      IsProbabilityMeasure P ∧
      IndepFun Prod.fst Prod.snd P ∧
      HasLaw Prod.fst (gaussianReal 0 (1 / (2 * a * β)).toNNReal) P ∧
      Integrable (fun x => a * x.1 ^ 2) P ∧
      (∫ x, a * x.1 ^ 2 ∂P) = 1 / (2 * β) ∧
      1 / (2 * β) = kB * T / 2) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
      let Q : (Fin n → ℝ) → ℝ := fun q => q ⬝ᵥ (A *ᵥ q)
      let H : (Fin n → ℝ) × (Fin d → ℝ) → ℝ := fun x => Q x.1 + K x.2
      let Z : ℝ := ∫ x, Real.exp (-β * H x)
      let P : Measure ((Fin n → ℝ) × (Fin d → ℝ)) :=
        volume.tilted (fun x => -β * H x)
      Integrable (fun x => Real.exp (-β * H x)) ∧ 0 < Z ∧
      IsProbabilityMeasure P ∧ Integrable (fun x => Q x.1) P ∧
      (∫ x, Q x.1 ∂P) = (n : ℝ) / (2 * β) ∧
      (n : ℝ) / (2 * β) = (n : ℝ) * kB * T / 2)

end WantedExt.Physics
