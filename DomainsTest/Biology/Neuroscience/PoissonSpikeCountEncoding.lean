/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.PoissonSpikeCountEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Poisson spike-count encoding

The model in `DomainsTest.Biology.Neuroscience.PoissonSpikeCountEncoding` has two channels with
exposures `(2, 3)` and two stimuli with rates `(1, 2)` and `(3, 1)`. The independent Poisson means
are therefore `(2, 6)` and `(6, 3)`. Tests use both stimuli and count vectors containing zero and
positive observations. An additional example checks the empty index type.

## Main results

* `DomainsTest.Biology.Neuroscience.PoissonSpikeCountEncoding.Δ` and
  `DomainsTest.Biology.Neuroscience.PoissonSpikeCountEncoding.r` specify the exposures and stimulus
  rates; `DomainsTest.Biology.Neuroscience.PoissonSpikeCountEncoding.P` is their product-Poisson
  response law.
* `DomainsTest.Biology.Neuroscience.PoissonSpikeCountEncoding.likelihood` applies
  `WantedExt.Biology.PoissonSpikeCountEncodingWanted.poisson_spike_count_likelihood` to this
  model. The examples evaluate its likelihood at `(0, 2)` and `(3, 0)`.

Sources: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge
University Press, 2014), §10.2.1, Eqs. (10.21)–(10.23),
https://neuronaldynamics.epfl.ch/online/Ch10.S2.html; §11.3.1, Fig. 11.10,
https://neuronaldynamics.epfl.ch/online/Ch11.S3.html.
-/

namespace DomainsTest.Biology.Neuroscience.PoissonSpikeCountEncoding

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.PoissonLikelihood
open WantedExt.Biology.PoissonSpikeCountEncodingWanted
open scoped NNReal

private noncomputable def Δ : Fin 2 → ℝ≥0 := ![2, 3]

private noncomputable def r (s : Bool) : Fin 2 → ℝ≥0 :=
  if s then ![3, 1] else ![1, 2]

private noncomputable def P (s : Bool) : Measure (Fin 2 → ℕ) :=
  Measure.pi fun i => poissonMeasure (Δ i * r s i)

private instance (s : Bool) : IsProbabilityMeasure (P s) := by
  unfold P
  infer_instance

private theorem likelihood (s : Bool) (n : Fin 2 → ℕ) :
    (P s).real {ω | ∀ i, ω i = n i} =
      ∏ i, poissonLik ((Δ i : ℝ) * (r s i : ℝ)) (n i) := by
  refine poisson_spike_count_likelihood Bool (Fin 2) (Fin 2 → ℕ) P Δ r ?_ ?_
    (fun _ i ω => ω i) (fun s i => ?_) (fun s => ?_) s n
  · intro i
    fin_cases i <;> norm_num [Δ]
  · intro s i
    cases s <;> fin_cases i <;> norm_num [r]
  · exact (measurePreserving_eval (fun i => poissonMeasure (Δ i * r s i)) i).hasLaw
  · exact iIndepFun_pi (X := fun _ (n : ℕ) => n) fun _ => measurable_id.aemeasurable

example : (P false).real {ω | ω 0 = 0 ∧ ω 1 = 2} =
    poissonLik 2 0 * poissonLik 6 2 := by
  convert likelihood false ![0, 2] using 1 <;>
    norm_num [Fin.forall_fin_two, Fin.prod_univ_two, Δ, r]

example : (P true).real {ω | ω 0 = 3 ∧ ω 1 = 0} =
    poissonLik 6 3 * poissonLik 3 0 := by
  convert likelihood true ![3, 0] using 1 <;>
    norm_num [Fin.forall_fin_two, Fin.prod_univ_two, Δ, r]

example : (Measure.pi fun _ : Fin 0 => poissonMeasure 1).real Set.univ = 1 := by
  have h := poisson_spike_count_likelihood Unit (Fin 0) (Fin 0 → ℕ)
    (fun _ => Measure.pi fun _ : Fin 0 => poissonMeasure 1)
    (fun _ => 1) (fun _ _ => 1) (fun _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ i ω => ω i)
    (fun _ i => by
      simpa only [mul_one] using
        (measurePreserving_eval (fun _ : Fin 0 => poissonMeasure 1) i).hasLaw)
    (fun _ => iIndepFun_pi (X := fun _ (n : ℕ) => n)
      (fun _ => measurable_id.aemeasurable)) () (fun _ => 0)
  convert h using 1 <;> simp

end DomainsTest.Biology.Neuroscience.PoissonSpikeCountEncoding
