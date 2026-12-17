/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

/-!
# Well-posedness and optimal radiotherapy of a Fisher–KPP brain-tumour model

The parabolic results of Chugunova, Ji, Taranets and Vasylyeva on the radiotherapy model of
`Domains.Biology.CancerGenomics.FisherKPPRadiotherapy`: local and global well-posedness, local
boundedness and the invariance of `0 ≤ u ≤ 1` for the Fisher–KPP equation
`u_t − ∇·(D(x) ∇u) = a(x, t) u (1 − u)` with Neumann condition, existence of an optimal
radiotherapy dose for the cumulative tumour burden, the first-order necessary condition through
the adjoint state, and the threshold form of an optimal dose. The model, the weak formulation,
the admissible doses, the cost, the adjoint state and the threshold form of a dose minimizing a
bounded linear functional (`exists_threshold_of_minimizes`) are defined and proved in the
`Domains` module.

## References

* M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain
  tumors*, arXiv:2409.17903v1 (2024), <https://doi.org/10.48550/arXiv.2409.17903>; published in
  Studies in Applied Mathematics 155 (2025) e70074, <https://doi.org/10.1111/sapm.70074>. Results
  are numbered as in the arXiv version: (2.4) of Section 2, Theorems 3.1–3.4, Corollary 3.1 and
  Remark 3.2 of Section 3, Section 4.2, and Theorems 8.1–8.3 and Lemma 8.2 of Section 8.
-/

open MeasureTheory Set Function
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.FisherKPPRadiotherapyWanted

/-- **Well-posedness and optimal radiotherapy control of a Fisher–KPP brain-tumour model**
(Chugunova, Ji, Taranets and Vasylyeva, Theorems 3.1–3.4, Corollary 3.1, Theorems 8.1–8.3 and
Lemma 8.2). Let `Ω ⊂ ℝ^d`, `d ∈ {1, 2, 3}`, be a bounded domain with smooth boundary
(`IsSmoothBoundedDomain`). Weak solutions are those of `IsFisherKPPWeakSolution` for
`u_t − ∇·(D ∇u) = a u (1 − u)` in `Ω_T = Ω × (0, T)`, `∇u · n = 0`, `u(·, 0) = u₀` (the source's
Definition 3.1, with the representative continuous from `[0, T]` into `L²(Ω)`); two weak solutions
are the same when they agree in `L²(Ω)` at every `t ∈ [0, T]`. A diffusivity `D` satisfies (3.2)
with constant `d₀` (`IsAdmissibleDiffusivity`: `d₀ > 0`, `D ∈ L^∞(Ω)`, `D ≥ d₀`), and a growth
rate `a(x, t)` (`a t x`) lies in `L^∞(Ω × (0, ∞))`. "Finite log-entropy" is (3.3)
(`LogEntropyFinite`: `v` almost everywhere measurable, `0 < v < 1` almost everywhere and
`∫_Ω (|ln v| + |ln (1 − v)|) dx < ∞`).

1. **Local well-posedness** (Theorem 3.1, with Theorem 3.3). For all `d₀ > 0`, `K` and `A` there
   is `T* > 0` such that for every such `D`, every `a` with `|a| ≤ A` almost everywhere on
   `Ω × (0, ∞)` and every `u₀ ∈ L²(Ω)` with `u₀ ≥ 0` and `‖u₀‖_{L²(Ω)} ≤ K`, there is a weak
   solution on `(0, T*)`, it is unique, and every weak solution on `(0, T*)` is nonnegative almost
   everywhere on `Ω_{T*}`. So `T*` depends on `u₀` and `a` only through `‖u₀‖_{L²}` and
   `‖a‖_{L^∞}`, on `D` only through `d₀`, and otherwise on the fixed domain `Ω`, which is chosen
   before `T*`: the proof of Theorem 3.1 (Section 4.2) bounds `T*` through the constants `c₁`
   and `c₂` of the Gagliardo–Nirenberg inequality (2.4) on `Ω`. If moreover `u₀` has finite
   log-entropy, then every weak solution on `(0, T*)` satisfies `0 ≤ u ≤ 1` almost everywhere on
   `Ω_{T*}`, has finite log-entropy `u(·, t)` for every `t ∈ [0, T*]` ((3.4)), and `ln u` and
   `ln (1 − u)` belong to `L²(0, T*; H¹(Ω))` (`IsSpatialWeakGradient`).
2. **Local boundedness** (Theorem 3.2). For every bound `U₀` there are `T** ∈ (0, T*]` and `C₀`
   such that, for the data of item 1 with moreover `u₀ ≤ U₀` almost everywhere, there is a weak
   solution on `(0, T**)` and every weak solution `u` on `(0, T**)` has `|u| ≤ C₀` almost
   everywhere on `Ω_{T**}`.
3. **Global solutions with finite log-entropy** (Corollary 3.1 with Theorem 3.3). If `u₀` has
   finite log-entropy, then for every `T > 0` there is a weak solution on `(0, T)`, it is unique,
   and every weak solution on `(0, T)` satisfies `0 ≤ u ≤ 1` almost everywhere on `Ω_T` and has
   finite log-entropy `u(·, t)` for every `t ∈ [0, T]`.
4. **Nonnegative growth rate** (Theorem 3.4 and Remark 3.2). If `a ≥ 0` almost everywhere on
   `Ω × (0, ∞)` (that is, `R ≤ ρ`) and `u₀ ∈ L²(Ω)`, `u₀ ≥ 0`, then for every `T > 0` there is a
   unique weak solution on `(0, T)`, every weak solution is nonnegative; if `u₀ ∈ L^∞(Ω)`, some
   `C₀` bounds `|u|` almost everywhere on `Ω_T` for every weak solution `u`; and if `u₀ ≤ 1`
   almost everywhere, then `u ≤ 1` almost everywhere on `Ω_T`: the biologically relevant set
   `0 ≤ u ≤ 1` is invariant.
5. **Optimal radiotherapy** (Theorems 8.1–8.3 and Lemma 8.2). Let `D` satisfy (3.2), `ρ > 0`,
   `M > 0`, and `u₀ ∈ L^∞(Ω)` with `u₀ ≥ 0`. There is `T₀ > 0` such that for every `T > 0` and
   `Γ > 0` with `Γ / M ≤ T |Ω|` (the condition (8.3) for admissible doses to exist,
   `exists_isAdmissibleDose_iff`) and with `T ≤ T₀`, or `M ≤ ρ`, or `u₀` of finite log-entropy:

    * every admissible dose `R` (`IsAdmissibleDose`: `R ∈ L^∞(Ω_T)`, `0 ≤ R ≤ M`,
      `∫∫_{Ω_T} R = Γ`) has a unique weak solution `u_R` on `(0, T)` with growth rate
      `a = ρ − R`, its state;
    * an optimal dose exists: some admissible `R*` with state `u*` minimizes the cumulative
      tumour burden `J(R) = ∫∫_{Ω_T} u_R` (`IsOptimalDose`);
    * for every optimal dose `R*` with state `u*`, the backward adjoint problem
      `Φ_t + ∇·(D ∇Φ) + (ρ − R*)(1 − 2u*) Φ = −1`, `∇Φ · n = 0`, `Φ(·, T) = 0`
      (`IsAdjointState`) has a weak solution `Φ` that is nonnegative and bounded on `Ω_T`, and
      every weak solution `Φ` of it gives the necessary condition
      `∫∫_{Ω_T} R* g ≤ ∫∫_{Ω_T} R g` for every admissible dose `R`, where
      `g = Φ u* (u* − 1)` is the switching function (`switchingFunction`);
    * for every optimal dose `R*` with state `u*` and every weak solution `Φ` of the adjoint
      problem that is nonnegative and essentially bounded on `Ω_T`, with `g = Φ u* (u* − 1)`,
      there is a threshold `κ` such that `R* = M` almost everywhere on `{g < κ}` and `R* = 0`
      almost everywhere on `{g > κ}`, and, if moreover the level set `{g = κ}` is null, `R*` is
      bang-bang: `R* ∈ {0, M}` almost everywhere on `Ω_T` (the threshold form of Theorem 8.3).

The threshold clause follows from the necessary condition by `exists_threshold_of_minimizes`
once `g` is essentially bounded on `Ω_T`; and `g ≤ 0` wherever `Φ ≥ 0` and `0 ≤ u* ≤ 1`
(`switchingFunction_bounds`). For `u₀ ≡ 0` under the hypotheses of item 5, the state of every
dose is `u ≡ 0` (`isFisherKPPWeakSolution_const` and uniqueness of the state), with `J = 0`, so
every admissible dose is optimal.

Source: M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for
brain tumors*, Studies in Applied Mathematics 155 (2025) e70074,
<https://doi.org/10.1111/sapm.70074>; read as arXiv:2409.17903v1 (2024), whose numbering is used
here: Definition 3.1, Theorems 3.1–3.4, Corollary 3.1, Remark 3.2, Section 4.2 and (2.4),
(8.1)–(8.4), Theorems 8.1–8.3, Lemma 8.2, (8.13) and (8.14). -/
public theorem_wanted fisherKPP_wellPosed_and_optimalRadiotherapy {d : ℕ} (hd₁ : 1 ≤ d)
    (hd₃ : d ≤ 3) {Ω : Set (E d)} (hΩ : IsSmoothBoundedDomain Ω) :
    -- 1. Local well-posedness, with the local log-entropy regularity; 2. local boundedness.
    (∀ d₀ K A : ℝ, 0 < d₀ → ∃ T₁ > 0,
      (∀ (D : E d → ℝ) (a : ℝ → E d → ℝ) (u₀ : E d → ℝ),
        IsAdmissibleDiffusivity Ω D d₀ →
        MemLp (uncurry a) ∞ (volume.restrict (Ioi 0 ×ˢ Ω)) →
        (∀ᵐ p ∂(volume.restrict (Ioi 0 ×ˢ Ω)), |a p.1 p.2| ≤ A) →
        MemLp u₀ 2 (volume.restrict Ω) → 0 ≤ᵐ[volume.restrict Ω] u₀ →
        eLpNorm u₀ 2 (volume.restrict Ω) ≤ ENNReal.ofReal K →
        (∃ u, IsFisherKPPWeakSolution Ω D a u₀ T₁ u) ∧
        (∀ u v, IsFisherKPPWeakSolution Ω D a u₀ T₁ u → IsFisherKPPWeakSolution Ω D a u₀ T₁ v →
          ∀ t ∈ Icc 0 T₁, u t =ᵐ[volume.restrict Ω] v t) ∧
        (∀ u, IsFisherKPPWeakSolution Ω D a u₀ T₁ u →
          0 ≤ᵐ[volume.restrict (Ioo 0 T₁ ×ˢ Ω)] uncurry u) ∧
        (LogEntropyFinite Ω u₀ → ∀ u, IsFisherKPPWeakSolution Ω D a u₀ T₁ u →
          (∀ᵐ p ∂(volume.restrict (Ioo 0 T₁ ×ˢ Ω)), 0 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ 1) ∧
          (∀ t ∈ Icc 0 T₁, LogEntropyFinite Ω (u t)) ∧
          (∃ Dl, IsSpatialWeakGradient Ω T₁ (fun t x => Real.log (u t x)) Dl) ∧
          ∃ Dl, IsSpatialWeakGradient Ω T₁ (fun t x => Real.log (1 - u t x)) Dl)) ∧
      ∀ U₀ : ℝ, ∃ T₂ ∈ Ioc 0 T₁, ∃ C₀ : ℝ, ∀ (D : E d → ℝ) (a : ℝ → E d → ℝ) (u₀ : E d → ℝ),
        IsAdmissibleDiffusivity Ω D d₀ →
        MemLp (uncurry a) ∞ (volume.restrict (Ioi 0 ×ˢ Ω)) →
        (∀ᵐ p ∂(volume.restrict (Ioi 0 ×ˢ Ω)), |a p.1 p.2| ≤ A) →
        MemLp u₀ 2 (volume.restrict Ω) → 0 ≤ᵐ[volume.restrict Ω] u₀ →
        eLpNorm u₀ 2 (volume.restrict Ω) ≤ ENNReal.ofReal K →
        (∀ᵐ x ∂(volume.restrict Ω), u₀ x ≤ U₀) →
        (∃ u, IsFisherKPPWeakSolution Ω D a u₀ T₂ u) ∧
        ∀ u, IsFisherKPPWeakSolution Ω D a u₀ T₂ u →
          ∀ᵐ p ∂(volume.restrict (Ioo 0 T₂ ×ˢ Ω)), |u p.1 p.2| ≤ C₀) ∧
    -- 3. Global solutions with finite log-entropy.
    (∀ (D : E d → ℝ) (d₀ : ℝ) (a : ℝ → E d → ℝ) (u₀ : E d → ℝ),
      IsAdmissibleDiffusivity Ω D d₀ → MemLp (uncurry a) ∞ (volume.restrict (Ioi 0 ×ˢ Ω)) →
      LogEntropyFinite Ω u₀ → ∀ T > 0,
        (∃ u, IsFisherKPPWeakSolution Ω D a u₀ T u) ∧
        (∀ u v, IsFisherKPPWeakSolution Ω D a u₀ T u → IsFisherKPPWeakSolution Ω D a u₀ T v →
          ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] v t) ∧
        ∀ u, IsFisherKPPWeakSolution Ω D a u₀ T u →
          (∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), 0 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ 1) ∧
          ∀ t ∈ Icc 0 T, LogEntropyFinite Ω (u t)) ∧
    -- 4. Nonnegative growth rate: global solutions, boundedness and invariance of `[0, 1]`.
    (∀ (D : E d → ℝ) (d₀ : ℝ) (a : ℝ → E d → ℝ) (u₀ : E d → ℝ),
      IsAdmissibleDiffusivity Ω D d₀ → MemLp (uncurry a) ∞ (volume.restrict (Ioi 0 ×ˢ Ω)) →
      0 ≤ᵐ[volume.restrict (Ioi 0 ×ˢ Ω)] uncurry a →
      MemLp u₀ 2 (volume.restrict Ω) → 0 ≤ᵐ[volume.restrict Ω] u₀ → ∀ T > 0,
        (∃ u, IsFisherKPPWeakSolution Ω D a u₀ T u) ∧
        (∀ u v, IsFisherKPPWeakSolution Ω D a u₀ T u → IsFisherKPPWeakSolution Ω D a u₀ T v →
          ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] v t) ∧
        (∀ u, IsFisherKPPWeakSolution Ω D a u₀ T u →
          0 ≤ᵐ[volume.restrict (Ioo 0 T ×ˢ Ω)] uncurry u) ∧
        (MemLp u₀ ∞ (volume.restrict Ω) → ∃ C₀ : ℝ, ∀ u, IsFisherKPPWeakSolution Ω D a u₀ T u →
          ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), |u p.1 p.2| ≤ C₀) ∧
        ((∀ᵐ x ∂(volume.restrict Ω), u₀ x ≤ 1) → ∀ u, IsFisherKPPWeakSolution Ω D a u₀ T u →
          ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), u p.1 p.2 ≤ 1)) ∧
    -- 5. Optimal radiotherapy: unique solvability for every admissible dose, existence of an
    -- optimal dose, the necessary condition through the adjoint state, and the threshold form.
    ∀ (D : E d → ℝ) (d₀ ρ M : ℝ) (u₀ : E d → ℝ), IsAdmissibleDiffusivity Ω D d₀ → 0 < ρ →
      0 < M → MemLp u₀ ∞ (volume.restrict Ω) → 0 ≤ᵐ[volume.restrict Ω] u₀ →
      ∃ T₀ > 0, ∀ T Γ : ℝ, 0 < T → 0 < Γ → Γ / M ≤ T * volume.real Ω →
        (T ≤ T₀ ∨ M ≤ ρ ∨ LogEntropyFinite Ω u₀) →
        (∀ R, IsAdmissibleDose Ω T M Γ R →
          (∃ u, IsFisherKPPWeakSolution Ω D (fun t x => ρ - R t x) u₀ T u) ∧
          ∀ u v, IsFisherKPPWeakSolution Ω D (fun t x => ρ - R t x) u₀ T u →
            IsFisherKPPWeakSolution Ω D (fun t x => ρ - R t x) u₀ T v →
              ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] v t) ∧
        (∃ R u, IsOptimalDose Ω D ρ u₀ T M Γ R u) ∧
        ∀ R u, IsOptimalDose Ω D ρ u₀ T M Γ R u →
          (∃ Φ, IsAdjointState Ω D ρ R u T Φ ∧
            0 ≤ᵐ[volume.restrict (Ioo 0 T ×ˢ Ω)] uncurry Φ ∧
            ∃ C : ℝ, ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), |Φ p.1 p.2| ≤ C) ∧
          (∀ Φ, IsAdjointState Ω D ρ R u T Φ → ∀ R', IsAdmissibleDose Ω T M Γ R' →
            ∫ p in Ioo 0 T ×ˢ Ω, R p.1 p.2 * switchingFunction Φ u p.1 p.2 ≤
              ∫ p in Ioo 0 T ×ˢ Ω, R' p.1 p.2 * switchingFunction Φ u p.1 p.2) ∧
          ∀ Φ, IsAdjointState Ω D ρ R u T Φ →
            0 ≤ᵐ[volume.restrict (Ioo 0 T ×ˢ Ω)] uncurry Φ →
            (∃ C : ℝ, ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), |Φ p.1 p.2| ≤ C) →
            ∃ κ : ℝ,
              (∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)),
                switchingFunction Φ u p.1 p.2 < κ → R p.1 p.2 = M) ∧
              (∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)),
                κ < switchingFunction Φ u p.1 p.2 → R p.1 p.2 = 0) ∧
              (volume.restrict (Ioo 0 T ×ˢ Ω) {p | switchingFunction Φ u p.1 p.2 = κ} = 0 →
                ∀ᵐ p ∂(volume.restrict (Ioo 0 T ×ˢ Ω)), R p.1 p.2 = 0 ∨ R p.1 p.2 = M)

end WantedExt.Biology.CancerGenomics.FisherKPPRadiotherapyWanted
