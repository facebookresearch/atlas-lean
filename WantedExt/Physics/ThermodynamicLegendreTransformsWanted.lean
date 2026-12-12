/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.Analysis.Convex.FenchelMoreau

/-! # Thermodynamic potentials as partial Legendre–Fenchel transforms -/

open MathlibExt.Analysis.Convex.FenchelMoreau

namespace WantedExt.Physics

/-- For a real internal energy `U` and admissible set `D`, `F(T,V,N)` is the extended-real infimum
of `U(s,V,N) − T s` over `s` with `(s,V,N) ∈ D`, with empty infimum `+∞`. -/
public noncomputable def helmholtzEnergy (D : Set (ℝ × ℝ × ℝ))
    (U : ℝ × ℝ × ℝ → ℝ) (T V N : ℝ) : EReal := by
  classical
  exact -fenchelConj (fun S => if (S, V, N) ∈ D then (U (S, V, N) : EReal) else ⊤)
    (T • ContinuousLinearMap.id ℝ ℝ)

/-- For a real internal energy `U` and admissible set `D`, `H(S,P,N)` is the extended-real infimum
of `U(S,v,N) + P v` over `v` with `(S,v,N) ∈ D`, with empty infimum `+∞`. -/
public noncomputable def enthalpyEnergy (D : Set (ℝ × ℝ × ℝ))
    (U : ℝ × ℝ × ℝ → ℝ) (S P N : ℝ) : EReal := by
  classical
  exact -fenchelConj (fun V => if (S, V, N) ∈ D then (U (S, V, N) : EReal) else ⊤)
    ((-P) • ContinuousLinearMap.id ℝ ℝ)

/-- For a real internal energy `U` and admissible set `D`, `G(T,P,N)` is the extended-real infimum
of `U(s,v,N) − T s + P v` over pairs `(s,v)` with `(s,v,N) ∈ D`, with empty infimum `+∞`. -/
public noncomputable def gibbsEnergy (D : Set (ℝ × ℝ × ℝ))
    (U : ℝ × ℝ × ℝ → ℝ) (T P N : ℝ) : EReal := by
  classical
  exact -fenchelConj (fun q : ℝ × ℝ =>
    if (q.1, q.2, N) ∈ D then (U (q.1, q.2, N) : EReal) else ⊤)
    (T • ContinuousLinearMap.fst ℝ ℝ ℝ - P • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- At an admissible state `x = (S,V,N)`, let `T = ∂ₛU`, `P = −∂ᵥU` and `μ = ∂ₙU`, each partial
holding the other two coordinates fixed. The potentials are the infima over their admissible slices
and at the conjugate arguments have values `F = U − TS`, `H = U + PV` and `G = U − TS + PV`. Along a
differentiable state curve, `U′ = TS′ − PV′ + μN′`. When `T′` and `P′` exist along the curve,
`F′ = −ST′ − PV′ + μN′`, `H′ = TS′ + VP′ + μN′` and `G′ = −ST′ + VP′ + μN′`. If every fixed-`N`
slice is strictly convex and C², the minimizers at those conjugate arguments are uniquely `S`, `V`
and `(S,V)` respectively, and
`U = sup_t(F(t,V,N) + tS) = sup_p(H(S,p,N) − pV) = sup_{t,p}(G(t,p,N) + tS − pV)`.

The domain is open and nonempty, with positive volume and amount. Internal energy is
real-valued without a positivity or homogeneity restriction. Temperature, pressure and
chemical potential are defined directly from its partial derivatives, with positive
temperature and pressure on the domain. The first law is the chain rule in these energy
coordinates. Infima are restricted to admissible slices; outside the domain the energy is
`+∞`. Differentials are along differentiable equilibrium curves with explicit derivatives
of `T` and `P`; no invertible-Hessian assumption is made. For the refinement, a state `x ∈ D`
is the written-out witness that `(T x, -P x)` belongs to the partial-gradient range.

Callen, ch. 5, §§5.1–5.3, is thermodynamic background; Zia, Redish and McKay, §VI, give the Legendre
sign conventions and the two-variable energy identities. The admissible-slice extended-real
formulation, curve derivatives with varying amount, and inverse supremum identities on the gradient
range without a nonsingular-Hessian assumption are the formulation used here.

Sources: H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed.
(Wiley, 1985), Chapter 5, Sections 5.1–5.3; R. K. P. Zia, E. F. Redish and S. R. McKay,
“Making sense of the Legendre transform”, *American Journal of Physics* 77, 614–622 (2009),
https://doi.org/10.1119/1.3119512. -/
public theorem_wanted thermodynamic_legendre_transforms
    (D : Set (ℝ × ℝ × ℝ)) (U : ℝ × ℝ × ℝ → ℝ)
    (hOpen : IsOpen D) (hNonempty : D.Nonempty) (hConvex : ConvexOn ℝ D U)
    (hDiff : DifferentiableOn ℝ U D)
    (hDomain : ∀ x ∈ D, 0 < x.2.1 ∧ 0 < x.2.2)
    (hTemp : ∀ x ∈ D, 0 < deriv (fun s => U (s, x.2.1, x.2.2)) x.1)
    (hPressure : ∀ x ∈ D, 0 < -deriv (fun v => U (x.1, v, x.2.2)) x.2.1) :
    let T := fun x : ℝ × ℝ × ℝ => deriv (fun s => U (s, x.2.1, x.2.2)) x.1
    let P := fun x : ℝ × ℝ × ℝ => -deriv (fun v => U (x.1, v, x.2.2)) x.2.1
    let μ := fun x : ℝ × ℝ × ℝ => deriv (fun n => U (x.1, x.2.1, n)) x.2.2
    let F := helmholtzEnergy D U
    let H := enthalpyEnergy D U
    let G := gibbsEnergy D U
    (∀ (t v n : ℝ), F t v n =
      ⨅ s : {s : ℝ // (s, v, n) ∈ D}, ((U (s, v, n) - t * s : ℝ) : EReal)) ∧
    (∀ (s p n : ℝ), H s p n =
      ⨅ v : {v : ℝ // (s, v, n) ∈ D}, ((U (s, v, n) + p * v : ℝ) : EReal)) ∧
    (∀ (t p n : ℝ), G t p n =
      ⨅ q : {q : ℝ × ℝ // (q.1, q.2, n) ∈ D},
        ((U (q.1.1, q.1.2, n) - t * q.1.1 + p * q.1.2 : ℝ) : EReal)) ∧
    (∀ x ∈ D,
      0 < T x ∧ 0 < P x ∧
      deriv (fun s => U (s, x.2.1, x.2.2)) x.1 = T x ∧
      deriv (fun v => U (x.1, v, x.2.2)) x.2.1 = -P x ∧
      deriv (fun n => U (x.1, x.2.1, n)) x.2.2 = μ x ∧
      F (T x) x.2.1 x.2.2 = (U x - T x * x.1 : ℝ) ∧
      H x.1 (P x) x.2.2 = (U x + P x * x.2.1 : ℝ) ∧
      G (T x) (P x) x.2.2 = (U x - T x * x.1 + P x * x.2.1 : ℝ)) ∧
    (∀ (γ : ℝ → ℝ × ℝ × ℝ) (γ' : ℝ × ℝ × ℝ) (t : ℝ),
      γ t ∈ D → HasDerivAt γ γ' t →
      HasDerivAt (fun r => U (γ r))
        (T (γ t) * γ'.1 - P (γ t) * γ'.2.1 + μ (γ t) * γ'.2.2) t) ∧
    (∀ (γ : ℝ → ℝ × ℝ × ℝ) (γ' : ℝ × ℝ × ℝ) (t T' P' : ℝ),
      γ t ∈ D → HasDerivAt γ γ' t →
      HasDerivAt (fun r => T (γ r)) T' t →
      HasDerivAt (fun r => P (γ r)) P' t →
      HasDerivAt (fun r => (F (T (γ r)) (γ r).2.1 (γ r).2.2).toReal)
        (-(γ t).1 * T' - P (γ t) * γ'.2.1 + μ (γ t) * γ'.2.2) t ∧
      HasDerivAt (fun r => (H (γ r).1 (P (γ r)) (γ r).2.2).toReal)
        (T (γ t) * γ'.1 + (γ t).2.1 * P' + μ (γ t) * γ'.2.2) t ∧
      HasDerivAt (fun r => (G (T (γ r)) (P (γ r)) (γ r).2.2).toReal)
        (-(γ t).1 * T' + (γ t).2.1 * P' + μ (γ t) * γ'.2.2) t) ∧
    ((∀ n : ℝ,
      StrictConvexOn ℝ {q : ℝ × ℝ | (q.1, q.2, n) ∈ D}
        (fun q => U (q.1, q.2, n)) ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ => U (q.1, q.2, n))
        {q | (q.1, q.2, n) ∈ D}) →
      ∀ x ∈ D,
        (∀ s : ℝ, (s, x.2.1, x.2.2) ∈ D →
          (F (T x) x.2.1 x.2.2 = (U (s, x.2.1, x.2.2) - T x * s : ℝ) ↔
            s = x.1)) ∧
        (∀ v : ℝ, (x.1, v, x.2.2) ∈ D →
          (H x.1 (P x) x.2.2 = (U (x.1, v, x.2.2) + P x * v : ℝ) ↔
            v = x.2.1)) ∧
        (∀ q : ℝ × ℝ, (q.1, q.2, x.2.2) ∈ D →
          (G (T x) (P x) x.2.2 =
            (U (q.1, q.2, x.2.2) - T x * q.1 + P x * q.2 : ℝ) ↔
            q = (x.1, x.2.1))) ∧
        (U x : EReal) = (⨆ t : ℝ, F t x.2.1 x.2.2 + (t * x.1 : ℝ)) ∧
        (U x : EReal) = (⨆ p : ℝ, H x.1 p x.2.2 - (p * x.2.1 : ℝ)) ∧
        (U x : EReal) =
          (⨆ t : ℝ, ⨆ p : ℝ, G t p x.2.2 + (t * x.1 : ℝ) - (p * x.2.1 : ℝ)))

end WantedExt.Physics
