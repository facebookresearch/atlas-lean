/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# Weak formulation of a second-order linear hyperbolic initial-boundary-value problem

The weak solution concept for `u_{tt} + L(t) u = f` in the cylinder `U_T = U × (0, T)`
with homogeneous Dirichlet boundary data and initial data `u(0) = g`, `u_t(0) = h`: a
function `u ∈ L²(0, T; H¹_0(U))` with `u' ∈ L²(0, T; L²(U))` and `u'' ∈ L²(0, T; H^{-1}(U))`
satisfying the variational identity against every `v ∈ H¹_0(U)` for almost every `t`, and
the initial conditions `u(0) = g` in `L²(U)` and `u'(0) = h` in `H^{-1}(U)`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., AMS, 2010,
  https://doi.org/10.1090/gsm/019, Section 7.2.1, pp. 400-402.
-/

@[expose] public section

namespace MathlibExt.Analysis.HyperbolicWeakFormulationWanted

open MeasureTheory Filter Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (MemH10On IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemLqSobolev MemCSobolev IsWeakTimeDerivOn
  IsCylinderTestFunction timeDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (cylinder)

set_option autoImplicit false

/-- **Bilinear form of the hyperbolic operator.** For the supplied fields `Du` and `Dv`, the
value is `∫_U (∑ᵢⱼ aⁱʲ Duᵢ Dvⱼ + ∑ᵢ bⁱ Duᵢ v + c u v)`, with coefficients evaluated at `(x,t)`
and all other fields at `x`. The integral is zero if the integrand is not integrable. Under the
hypotheses of the weak formulation, with `Du` and `Dv` weak gradients of `u` and `v`, this is
the bilinear form `B[u,v;t]` of L. C. Evans, _Partial Differential Equations_, 2nd ed.,
§7.2.1. -/
noncomputable def hyperbolicBilin {n : ℕ} (U : Set (E n))
    (a : Fin n → Fin n → E n × ℝ → ℝ) (b : Fin n → E n × ℝ → ℝ) (c : E n × ℝ → ℝ)
    (t : ℝ) (u v : E n → ℝ) (Du Dv : Fin n → E n → ℝ) : ℝ :=
  ∫ x in U, ((∑ i, ∑ j, a i j (x, t) * Du i x * Dv j x) +
    (∑ i, b i (x, t) * Du i x * v x) + c (x, t) * u x * v x)

/-- **Distributional time derivative represented by a scalar and a flux.** On `(0,T) × U`, `u′`,
`f0` and every `Fᵢ` are locally integrable, and `∬ u′ ∂ₜψ = −∬ (f0 ψ + ∑ᵢ Fᵢ ∂ᵢψ)` for every
`ψ ∈ C_c^∞((0,T) × U)` (`IsCylinderTestFunction`), with `timeDeriv` and the classical spatial
partial derivatives `partialDeriv`. The weak-solution definition separately requires `f0` and
every `Fᵢ` to belong to `L²(0,T;L²(U))` (`MemLqSobolev`).

This is the distributional identity used for the second time derivative in the hyperbolic weak
formulation of L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 7.2.1. -/
def IsWeakTimeDerivHinvOn {n : ℕ} (T : ℝ) (U : Set (E n)) (u' f0 : ℝ → E n → ℝ)
    (F : Fin n → ℝ → E n → ℝ) : Prop :=
  LocallyIntegrableOn (Function.uncurry u')
      (MathlibExt.Analysis.PDE.CylinderSobolev.cylinder T U) ∧
    LocallyIntegrableOn (Function.uncurry f0)
      (MathlibExt.Analysis.PDE.CylinderSobolev.cylinder T U) ∧
    (∀ i, LocallyIntegrableOn (Function.uncurry (F i))
      (MathlibExt.Analysis.PDE.CylinderSobolev.cylinder T U)) ∧
    ∀ ψ : ℝ → E n → ℝ, IsCylinderTestFunction T U ψ →
      ∫ p in MathlibExt.Analysis.PDE.CylinderSobolev.cylinder T U,
          u' p.1 p.2 * timeDeriv ψ p.1 p.2 =
        -∫ p in MathlibExt.Analysis.PDE.CylinderSobolev.cylinder T U,
          (f0 p.1 p.2 * ψ p.1 p.2 + ∑ i, F i p.1 p.2 * partialDeriv i (ψ p.1) p.2)

/-- **Weak solution of a second-order linear hyperbolic initial-boundary-value problem.**
Let `U ⊆ ℝⁿ` be bounded and open, `T > 0`, and
`L(t) u = -∑_{ij} ∂_i(a^{ij}(·,t) ∂_j u) + ∑_i b^i(·,t) ∂_i u + c(·,t) u` uniformly elliptic
with symmetric `a^{ij} = a^{ji} ∈ C¹(Ū_T)` and `b^i, c ∈ C¹(Ū_T)`. Given
`f ∈ L²(0,T; L²(U))`, `g ∈ H¹_0(U)` and `h ∈ L²(U)`, a function `u ∈ L²(0,T; H¹_0(U))`
with `u' ∈ L²(0,T; L²(U))` and `u'' ∈ L²(0,T; H^{-1}(U))` is a weak solution of
`u_{tt} + L(t) u = f` in `U_T` with `u = 0` on `∂U × [0,T]`, `u(0) = g` and `u_t(0) = h`
if the variational identity `⟨u''(t), v⟩ + B[u(t), v; t] = (f(t), v)` holds for every
`v ∈ H¹_0(U)` and almost every `t ∈ (0,T)`, and `u(0) = g` in `L²(U)` and `u'(0) = h` in
`H^{-1}(U)` through the continuous representatives of `u` and `u'`.

This is the weak formulation of L. C. Evans, _Partial Differential Equations_, 2nd ed.,
Section 7.2.1, pp. 400-402. It is rendered with the repository's function-level Sobolev
classes: `u ∈ L²(0,T; H¹_0(U))` is `MemLqSobolev 2 1 2` with `MemH10On` almost everywhere;
`u'` is a weak time derivative (`IsWeakTimeDerivOn`) in `L²(0,T; L²(U))`; `u''` is an
`L²(0,T; H^{-1}(U))` function represented by `f0, F ∈ L²(0,T; L²(U))` with
`∂ₜu' = f0 - ∑ ∂ᵢFᵢ` distributionally (`IsWeakTimeDerivHinvOn`), and the duality pairing
`⟨u''(t), v⟩` is `∫_U (f0(t) v + ∑ Fᵢ(t) ∂ᵢv)`; `u(0) = g` is the `L²` limit of a continuous
representative (`MemCSobolev`), and `u'(0) = h` holds in `H^{-1}(U)` in that, for every
`v ∈ H¹_0(U)`, `t ↦ ∫_U u'(t) v` extends continuously to `[0,T]` with value `∫_U h v`
at `0`. -/
public def_wanted hyperbolic_weak_solution {n : ℕ} (U : Set (E n)) (T : ℝ)
    (a : Fin n → Fin n → E n × ℝ → ℝ) (b : Fin n → E n × ℝ → ℝ) (c : E n × ℝ → ℝ)
    (f : ℝ → E n → ℝ) (g h : E n → ℝ)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hT : 0 < T)
    (ha_C1 : ∀ (i j : Fin n), ContDiffOn ℝ 1 (a i j) (closure (cylinder U T)))
    (hb_C1 : ∀ (i : Fin n), ContDiffOn ℝ 1 (b i) (closure (cylinder U T)))
    (hc_C1 : ContDiffOn ℝ 1 c (closure (cylinder U T)))
    (ha_symm : ∀ (i j : Fin n) (z : E n × ℝ),
      z ∈ closure (cylinder U T) → a i j z = a j i z)
    {θ : ℝ} (hθ : 0 < θ)
    (hell : ∀ z ∈ cylinder U T, ∀ (ξ : Fin n → ℝ),
      θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j z * ξ i * ξ j)
    (hf : MemLqSobolev 2 0 2 T U f) (hg : MemH10On U g)
    (hh : MemLp h 2 (volume.restrict U)) :
    { P : (ℝ → E n → ℝ) → Prop //
      ∀ (u : ℝ → E n → ℝ), P u ↔
        ((MemLqSobolev 2 1 2 T U u) ∧
          (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemH10On U (u t)) ∧
          (∃ (u' : ℝ → E n → ℝ), IsWeakTimeDerivOn T U u u' ∧
            MemLqSobolev 2 0 2 T U u' ∧
            (∃ (f0 : ℝ → E n → ℝ) (F : Fin n → ℝ → E n → ℝ),
              MemLqSobolev 2 0 2 T U f0 ∧
              (∀ i, MemLqSobolev 2 0 2 T U (F i)) ∧
              IsWeakTimeDerivHinvOn T U u' f0 F ∧
              (∀ (v : E n → ℝ), MemH10On U v →
                ∀ (Dv : Fin n → E n → ℝ),
                  (∀ (j : Fin n), MemLp (Dv j) 2 (volume.restrict U) ∧
                    IsWeakPartialDerivOn U j v (Dv j)) →
                  (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
                    ∀ (Du : Fin n → E n → ℝ),
                      (∀ (i : Fin n), MemLp (Du i) 2 (volume.restrict U) ∧
                        IsWeakPartialDerivOn U i (u t) (Du i)) →
                      (((∫ x in U, (f0 t x * v x + ∑ i, F i t x * Dv i x)) +
                        hyperbolicBilin U a b c t (u t) v Du Dv) =
                        (∫ x in U, f t x * v x))))) ∧
            (∀ (v : E n → ℝ), MemH10On U v →
              ∃ (Fc : ℝ → ℝ), ContinuousOn Fc (Icc 0 T) ∧
                Fc =ᵐ[volume.restrict (Ioo 0 T)] (fun t => ∫ x in U, u' t x * v x) ∧
                Fc 0 = ∫ x in U, h x * v x) ∧
          (∃ (ũ : ℝ → E n → ℝ), MemCSobolev 0 T U ũ ∧
            Function.uncurry ũ =ᵐ[volume.restrict
              (MathlibExt.Analysis.PDE.CylinderSobolev.cylinder T U)]
              Function.uncurry u ∧
            ũ 0 =ᵐ[volume.restrict U] g))) }

end MathlibExt.Analysis.HyperbolicWeakFormulationWanted
