/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.TateLocal

@[expose] public section

noncomputable section

open MeasureTheory IsDedekindDomain
open scoped NumberField Topology

namespace LanglandsTunnell.TateLocal

def tateLaurentSpace (q : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  (Algebra.adjoin ℂ {fun s : ℂ => (q : ℂ) ^ s,
    fun s : ℂ => (q : ℂ) ^ (-s)}).toSubmodule

structure IsTateZetaContinuation (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    [LocallyCompactSpace (v.adicCompletion K)]
    (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]
    (χ : (v.adicCompletion K)ˣ →* ℂˣ) (σ t : ℝ)
    (A : (v.adicCompletion K → ℂ) → ℂ → ℂ) : Prop where
  absolute_convergence : ∀ f ∈ testSpace (v.adicCompletion K), ∀ s : ℂ,
    -σ < s.re →
      Integrable (fun x => f x * MulChar.ofUnitHom χ x * ((modulus x : ℝ) : ℂ) ^ s)
        (ENNReal.ofReal t • mulMeasure μ)
  holomorphic : ∀ f ∈ testSpace (v.adicCompletion K),
    DifferentiableOn ℂ (fun s => (t : ℂ) * localZeta μ f χ s) {s | -σ < s.re}
  normalized_entire : ∀ f ∈ testSpace (v.adicCompletion K), Differentiable ℂ (A f)
  agrees : ∀ f ∈ testSpace (v.adicCompletion K), ∀ s : ℂ,
    -σ < s.re → A f s = (t : ℂ) * localZeta μ f χ s / localLFactorAt K v χ s
  scaled_integral : ∀ f ∈ testSpace (v.adicCompletion K), ∀ s : ℂ,
    -σ < s.re →
      (t : ℂ) * localZeta μ f χ s =
        ∫ x, f x * MulChar.ofUnitHom χ x * ((modulus x : ℝ) : ℂ) ^ s
          ∂(ENNReal.ofReal t • mulMeasure μ)
  l_regular : ∀ s : ℂ, -σ < s.re → localLFactorAt K v χ s ≠ 0
  meromorphic : ∀ f ∈ testSpace (v.adicCompletion K),
    Meromorphic (fun s => A f s * localLFactorAt K v χ s)
  span : Submodule.span ℂ {g | ∃ f ∈ testSpace (v.adicCompletion K), A f = g} =
    tateLaurentSpace (Ideal.absNorm v.asIdeal)
  contains_one : ∃ f ∈ testSpace (v.adicCompletion K), A f = 1

/-- Tate's local functional equation, for the finite-place completion `F = Kᵥ` of a
number field `K`, with residue cardinality `q = N(v)`. This is the finite-completion
instance of the characteristic-zero nonarchimedean statement. The continuous
quasicharacter has a unique real modulus exponent. The nontrivial continuous unitary
additive character uses the positive Fourier kernel; self-duality of the additive
Haar measure is expressed by Fourier inversion on Schwartz–Bruhat functions.

For each positive scale `t` of the multiplicative measure `mulMeasure μ`, both `χ`
and `χ⁻¹` have entire normalized continuations, with absolute convergence and
holomorphy in their respective half-planes. The normalized functions span
`ℂ[q^s, q^{-s}]` and contain `1`. Multiplying the entire continuation by
`localLFactorAt` gives a meromorphic representative of the continued integral.
The same meromorphic gamma and entire nowhere-zero epsilon factors work for every
test function and every multiplicative scale; epsilon is `c a^{-s}` with `c ≠ 0`
and `a > 0`. The normalized equation holds pointwise, and the unnormalized equation
and gamma/L-factor relation hold as meromorphic germs. The latter also holds
pointwise away from both L-factor poles. The existing gamma and epsilon predicates
are asserted only in the simultaneous convergence strip.

The reciprocal L-factor is entire, and the L-factor is nonzero on a punctured
neighborhood of every parameter. This expresses meromorphic nonvanishing: the
prerequisite's totalized inverse is zero at poles, so global pointwise
nonvanishing is not asserted.

Sources: J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*
(1950; in *Algebraic Number Theory*, 1967), §§2.4–2.5, Theorem 2.4.1;
D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields* (1999),
Chapter 7, §7.1, Theorem 7-3 and Proposition 7-4,
https://doi.org/10.1007/978-1-4757-3085-2;
D. Bump, *Automorphic Forms and Representations* (1997), §3.1,
https://doi.org/10.1017/CBO9780511609572. -/
theorem_wanted tate_local_functional_equation (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    [LocallyCompactSpace (v.adicCompletion K)]
    (χ : (v.adicCompletion K)ˣ →* ℂˣ) (hχ : Continuous χ)
    (ψ : AddChar (v.adicCompletion K) ℂ) (hψ : Continuous ψ) (hψ₀ : ψ ≠ 1)
    (hunitary : ∀ x, ‖ψ x‖ = 1)
    (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]
    (hself : ∀ f ∈ testSpace (v.adicCompletion K),
      tateFourier ψ μ (tateFourier ψ μ f) = fun x => f (-x)) :
    let F := v.adicCompletion K
    let L := localLFactorAt K v
    ∃ σ : ℝ,
      (∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ σ) ∧
      (∀ τ : ℝ, (∀ u : Fˣ, ‖(χ u : ℂ)‖ = (modulus (u : F) : ℝ) ^ τ) → τ = σ) ∧
    ∃ (A B : ℝ → (F → ℂ) → ℂ → ℂ) (γ ε : ℂ → ℂ) (c : ℂ) (a : ℝ),
      Meromorphic γ ∧ Differentiable ℂ ε ∧ c ≠ 0 ∧ 0 < a ∧
      (∀ s, ε s = c * (a : ℂ) ^ (-s) ∧ ε s ≠ 0) ∧
      (∀ f ∈ testSpace F, tateFourier ψ μ f ∈ testSpace F) ∧
      (∀ η ∈ ({χ, χ⁻¹} : Set (Fˣ →* ℂˣ)),
        Differentiable ℂ (fun s => (L η s)⁻¹) ∧
        ∀ s : ℂ, ∀ᶠ z in 𝓝[≠] s, L η z ≠ 0) ∧
      (∀ s : ℂ,
        (fun z => γ z) =ᶠ[𝓝[≠] s]
          (fun z => ε z * L χ⁻¹ (1 - z) / L χ z)) ∧
      (∀ s : ℂ, L χ s ≠ 0 → L χ⁻¹ (1 - s) ≠ 0 →
        γ s = ε s * L χ⁻¹ (1 - s) / L χ s) ∧
      (∀ s : ℂ, -σ < s.re → s.re < 1 - σ →
        IsLocalGammaFactor μ ψ χ s (γ s) ∧
        IsLocalEpsilonFactorAt K v μ ψ χ s (ε s)) ∧
      ∀ t : ℝ, 0 < t →
        IsTateZetaContinuation K v μ χ σ t (A t) ∧
        IsTateZetaContinuation K v μ χ⁻¹ (-σ) t (B t) ∧
        (∀ f ∈ testSpace F, ∀ s : ℂ,
          A t f s = (t : ℂ) * A 1 f s ∧ B t f s = (t : ℂ) * B 1 f s) ∧
        (∀ f ∈ testSpace F, ∀ s : ℂ,
          B t (tateFourier ψ μ f) (1 - s) = ε s * A t f s) ∧
        (∀ f ∈ testSpace F, ∀ s : ℂ,
          (fun z => B t (tateFourier ψ μ f) (1 - z) * L χ⁻¹ (1 - z))
            =ᶠ[𝓝[≠] s] (fun z => γ z * (A t f z * L χ z)))

end LanglandsTunnell.TateLocal
