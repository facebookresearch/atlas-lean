/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainChapmanKolmogorov
public import MathlibExt.Probability.MarkovChainConstruction
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CondDistrib

/-!
# The coordinate process of the canonical Markov chain

Let `κ` be a Markov kernel on a nonempty standard Borel space `S` and `μ` a probability measure
on `S`. Under the canonical Markov chain measure `markovChainMeasure κ μ` on the path space
`ℕ → S`, the coordinate process `Xₙ(ω) = ωₙ` is a Markov chain with transition kernel `κ` with
respect to its natural filtration `Filtration.piLE`, in the sense of `IsMarkovChain`; its initial
law is `μ` (`markovChainMeasure_initial_distribution`), and when `μ` is the point mass at `x`,
`X₀ = x` almost surely. So every result stated for a process satisfying `IsMarkovChain` applies
to this canonical construction.

For a finite initial measure, `MathlibExt.Probability.MarkovPropertyChain.markov_property_full`
gives a stronger Markov property of the same measure (`MarkovChainPathMeasure S μ κ` is
`markovChainMeasure κ μ`): it conditions bounded measurable functionals of the shifted path on
the filtration `pathFiltration`. `IsMarkovChain` is the one-step form that the Chapman–Kolmogorov
results (`IsMarkovChain.map_eq_bind_pow`) take as their hypothesis.

## Main results

* `isMarkovChain_markovChainMeasure`: the coordinate process is a Markov chain with transition
  kernel `κ` for `Filtration.piLE`.
* `ae_eval_zero_markovChainMeasure_dirac`: started from the point mass at `x`, it is at `x` at
  time `0` almost surely.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press (2019),
  §5.2, Theorem 5.2.1 (checked against the author's PDF, Version 5, January 11, 2019).
* S. Sheffield, 18.175 Theory of Probability, MIT OpenCourseWare (Spring 2014), Lecture 30,
  slide 19, and Lecture 31, slide 12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov

namespace MathlibExt.Probability.MarkovChainConstruction

variable {S : Type*} [MeasurableSpace S]

/-- **The coordinate process of the canonical Markov chain is a Markov chain.** Let `S` be a
nonempty standard Borel space, `κ` a Markov kernel from `S` to `S` and `μ` a probability measure
on `S`, and let `P_μ = markovChainMeasure κ μ` be the canonical Markov chain measure on the path
space `S^ℕ`. Write `Xₙ(ω) = ωₙ` and `ℱₙ = σ(X₀, …, Xₙ)` (`Filtration.piLE`). Then `(Xₙ)` is
adapted to `(ℱₙ)` and, for every `n ∈ ℕ` and every measurable `B ⊆ S`,
`P_μ(X_{n+1} ∈ B | ℱₙ) = κ(Xₙ, B)` `P_μ`-almost surely: `(Xₙ)` satisfies `IsMarkovChain` with
transition kernel `κ`.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press
(2019), §5.2, Theorem 5.2.1 (checked against the author's PDF, Version 5, January 11, 2019), and
S. Sheffield, 18.175 Theory of Probability, MIT OpenCourseWare (Spring 2014), Lecture 30,
slide 19, and Lecture 31, slide 12: the coordinate process under the canonical measure `P_μ` is a
Markov chain with transition probability `κ`, for `ℱₙ = σ(X₀, …, Xₙ)` in Durrett. Both build
`P_μ` with Kolmogorov's extension theorem (Durrett on a nice space); `markovChainMeasure` is
Mathlib's Ionescu–Tulcea trajectory measure. The proof, which
follows `FiniteMarkovChain.isFiniteMarkovChain_markovChainMeasure`, combines the conditional
distributions of the canonical measure (`markovChainMeasure_condDistrib`, from Mathlib's
`Kernel.condDistrib_trajMeasure`) with Mathlib's `condExp_ae_eq_integral_condDistrib`. -/
theorem isMarkovChain_markovChainMeasure (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S)
    [IsProbabilityMeasure μ] [StandardBorelSpace S] [Nonempty S] :
    IsMarkovChain (fun n (ω : ℕ → S) ↦ ω n) Filtration.piLE κ (markovChainMeasure κ μ) := by
  constructor
  · intro n
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n)).comp
      (comap_measurable (Preorder.frestrictLe n))
  · intro n B hB
    let f : S → ℝ := B.indicator fun _ ↦ 1
    have hf : StronglyMeasurable f := stronglyMeasurable_const.indicator hB
    have hY : Measurable fun ω : ℕ → S ↦ ω (n + 1) := measurable_pi_apply (n + 1)
    have hH : Measurable (Preorder.frestrictLe n : (ℕ → S) → ((k : Finset.Iic n) → S)) :=
      Preorder.measurable_frestrictLe n
    have hi : Integrable (fun ω : ℕ → S ↦ f (ω (n + 1))) (markovChainMeasure κ μ) :=
      (integrable_const (1 : ℝ)).indicator (hY hB)
    have he := condExp_ae_eq_integral_condDistrib hH hY.aemeasurable hf hi
    have hd : ∀ᵐ ω ∂markovChainMeasure κ μ,
        condDistrib (fun z : ℕ → S ↦ z (n + 1)) (Preorder.frestrictLe n)
          (markovChainMeasure κ μ) (Preorder.frestrictLe n ω) =
            markovLiftKernel κ n (Preorder.frestrictLe n ω) :=
      ae_of_ae_map hH.aemeasurable (markovChainMeasure_condDistrib κ μ n)
    change (markovChainMeasure κ μ)[fun ω ↦ f (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[markovChainMeasure κ μ] fun ω ↦ (κ (ω n) B).toReal
    rw [Filtration.piLE_eq_comap_frestrictLe]
    filter_upwards [he, hd] with ω heω hdω
    rw [hdω] at heω
    refine heω.trans ?_
    simp only [markovLiftKernel, Kernel.comap_apply, Preorder.frestrictLe_apply, f]
    rw [integral_indicator_const _ hB, smul_eq_mul, mul_one, measureReal_def]

/-- **The canonical Markov chain started at a point is there at time zero.** Let `S` be a
measurable space with measurable singletons, `κ` a Markov kernel from `S` to `S` and `x ∈ S`.
Under the canonical Markov chain measure `markovChainMeasure κ (Measure.dirac x)` on the path
space `S^ℕ`, the initial coordinate `ω₀` equals `x` almost surely.

Source: original to this formalization, read off the initial distribution
(`markovChainMeasure_initial_distribution`) with Mathlib's `HasLaw.ae_eq_of_dirac`; it extends the
finite-state `FiniteMarkovChain.ae_eval_zero_markovChainMeasure` to every Markov kernel. -/
theorem ae_eval_zero_markovChainMeasure_dirac [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] (x : S) :
    ∀ᵐ ω ∂markovChainMeasure κ (Measure.dirac x), ω 0 = x :=
  (HasLaw.mk (measurable_pi_apply 0).aemeasurable
    (markovChainMeasure_initial_distribution κ (Measure.dirac x))).ae_eq_of_dirac

end MathlibExt.Probability.MarkovChainConstruction
