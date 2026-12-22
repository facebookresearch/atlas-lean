/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import WantedExt.Physics.AsymptoticStructure.Common

/-! # The Petrov classification of the Weyl tensor

Complex two-forms at a point are arrays `F : Fin 4 → Fin 4 → ℂ` of coordinate components.
-/

open Set Matrix Polynomial
open scoped ContDiff

namespace WantedExt.Physics.AsymptoticStructure

@[expose] public section

/-- The Levi-Civita symbol `ε_{abcd}`: the determinant of the matrix whose rows are the standard
basis vectors `e_a, e_b, e_c, e_d`, i.e. the sign of the permutation `(a, b, c, d)` of
`(0, 1, 2, 3)`, and `0` if two indices coincide. -/
def asLeviCivita (a b c d : Fin 4) : ℝ :=
  (Matrix.of fun i j => if ![a, b, c, d] i = j then (1 : ℝ) else 0).det

/-- The Hodge dual of a complex two-form in a metric `G`:
`(⋆F)_{ab} = (√|det G| / 2) ε_{abcd} G^{ce} G^{df} F_{ef}`. -/
noncomputable def asHodgeStar (G : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → ℂ) :
    Fin 4 → Fin 4 → ℂ :=
  fun a b => ((Real.sqrt |G.det| / 2 : ℝ) : ℂ) * ∑ c, ∑ d, ∑ e, ∑ f,
    ((asLeviCivita a b c d * G⁻¹ c e * G⁻¹ d f : ℝ) : ℂ) * F e f

/-- The space `Λ₊` of self-dual bivectors: the complex span of the antisymmetric complex
two-forms `F` with `⋆F = -i F` (a set that is already a complex subspace). -/
noncomputable def asSelfDualBivectors (G : Matrix (Fin 4) (Fin 4) ℝ) :
    Submodule ℂ (Fin 4 → Fin 4 → ℂ) :=
  Submodule.span ℂ
    {F | (∀ a b, F a b = -F b a) ∧ asHodgeStar G F = -Complex.I • F}

/-- The Weyl tensor acting on two-forms: `Q(F)_{ab} = (1/2) C_{ab}{}^{cd} F_{cd}
= (1/2) C_{abef} G^{ec} G^{fd} F_{cd}`. -/
noncomputable def asWeylBivectorMap (G : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun a b => ∑ c, ∑ d, ∑ e, ∑ f, ((W a b e f * G⁻¹ e c * G⁻¹ f d / 2 : ℝ) : ℂ) * F c d

/-- The six Petrov types of an endomorphism `Q` of `Λ₊`, indexed `0, …, 5` for
I, D, II, III, N, O:
* I: the characteristic polynomial has three distinct roots (diagonalizable, distinct
  eigenvalues);
* D: `charpoly Q = (X - λ)² (X + 2λ)` with `λ ≠ 0` and `(Q - λ)(Q + 2λ) = 0`;
* II: `charpoly Q = (X - λ)² (X + 2λ)` with `λ ≠ 0` and `(Q - λ)(Q + 2λ) ≠ 0`;
* III: `Q³ = 0` and `Q² ≠ 0`;
* N: `Q ≠ 0` and `Q² = 0`;
* O: `Q = 0`. -/
noncomputable def asPetrovType {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V]
    [Module.Finite ℂ V] (Q : V →ₗ[ℂ] V) : Fin 6 → Prop :=
  ![∃ a b c : ℂ, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      LinearMap.charpoly Q = (X - C a) * (X - C b) * (X - C c),
    ∃ l : ℂ, l ≠ 0 ∧ LinearMap.charpoly Q = (X - C l) ^ 2 * (X - C (-2 * l)) ∧
      (Q - l • LinearMap.id) * (Q + (2 * l) • LinearMap.id) = 0,
    ∃ l : ℂ, l ≠ 0 ∧ LinearMap.charpoly Q = (X - C l) ^ 2 * (X - C (-2 * l)) ∧
      (Q - l • LinearMap.id) * (Q + (2 * l) • LinearMap.id) ≠ 0,
    Q ^ 3 = 0 ∧ Q ^ 2 ≠ 0,
    Q ≠ 0 ∧ Q ^ 2 = 0,
    Q = 0]

/-- A nonzero null vector: `k ≠ 0` and `G(k, k) = 0`. -/
def asIsNullVec (G : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) : Prop :=
  k ≠ 0 ∧ k ⬝ᵥ (G *ᵥ k) = 0

open scoped Classical in
/-- The Bel order of a vector `k` for a Weyl tensor `W` (with `k_e = G_{ef} k^f`):
`4` if `C_{abcd} k^c = 0`; else `3` if `C_{abc[d} k_{e]} k^c = 0`; else `2` if
`C_{abc[d} k_{e]} k^b k^c = 0`; else `1` if `k_{[e} C_{a]bc[d} k_{f]} k^b k^c = 0`; else `0`.
For a nonzero null `k` and `W ≠ 0`, it is the multiplicity of `k` as a principal null
direction (the Bel criteria). -/
noncomputable def asBelOrder (G : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (k : Fin 4 → ℝ) : ℕ :=
  let kl := asLower G k
  if ∀ a b d, ∑ c, W a b c d * k c = 0 then 4
  else if ∀ a b d e, ∑ c, (W a b c d * kl e - W a b c e * kl d) * k c = 0 then 3
  else if ∀ a d e, ∑ b, ∑ c, (W a b c d * kl e - W a b c e * kl d) * k b * k c = 0 then 2
  else if ∀ e a d f, ∑ b, ∑ c, (kl e * W a b c d * kl f - kl a * W e b c d * kl f -
      kl e * W a b c f * kl d + kl a * W e b c f * kl d) * k b * k c = 0 then 1
  else 0

/-- The principal null directions of `W` realize the multiplicity pattern `ord`: there are
pairwise non-proportional nonzero null vectors `k₁, …, k_m` with Bel orders `ord i`, and every
principal null direction (nonzero null `l` with Bel order `≥ 1`) is proportional to one of
them. -/
def asPNDPattern (G : Matrix (Fin 4) (Fin 4) ℝ) (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (m : ℕ) (ord : Fin m → ℕ) : Prop :=
  ∃ k : Fin m → Fin 4 → ℝ, (∀ i, asIsNullVec G (k i) ∧ asBelOrder G W (k i) = ord i) ∧
    (∀ i j, i ≠ j → ¬ ∃ t : ℝ, k i = t • k j) ∧
    ∀ l : Fin 4 → ℝ, asIsNullVec G l → 1 ≤ asBelOrder G W l → ∃ i, ∃ t : ℝ, l = t • k i

end

/-- **Petrov classification.** Let `g` be a smooth Lorentzian metric of signature `(-,+,+,+)`
in coordinates on an open `U ⊆ ℝ⁴`, `x ∈ U`, `G = g(x)`, and `C_abcd` its Weyl tensor at `x`
(`asCoordWeyl`, `C = Riem - (g ∧ Ric terms) + (R/3) g ∧ g`). Let `Λ₊` be the self-dual
bivectors (`⋆F = -i F`, `asSelfDualBivectors`) and `Q(F)_ab = (1/2) C_ab^cd F_cd`
(`asWeylBivectorMap`). Then `Λ₊` is three-dimensional, `Q` maps `Λ₊` into itself, the
restriction `Q₊` is traceless, and exactly one of the types I, D, II, III, N, O holds for `Q₊`
(`asPetrovType`). Moreover, if `C ≠ 0`, the types are characterized by the multiplicity pattern
of the principal null directions, with multiplicities given by the Bel criteria
(`asBelOrder`, `asPNDPattern`): `{1,1,1,1}` for I, `{2,1,1}` for II, `{2,2}` for D, `{3,1}`
for III and `{4}` for N. The Bel criteria encode the root multiplicities of the Weyl spinor's
binary quartic in Penrose's factorization `Ψ_ABCD = α_(A β_B γ_C δ_D)`.

Sources: A. Z. Petrov, Uch. Zap. Kazan. Gos. Univ. 114 (1954), 55–69, English translation
"The classification of spaces defining gravitational fields", Gen. Relativ. Gravit. 32 (2000),
1665–1685, doi:10.1023/A:1001910908054; R. Penrose, "A spinor approach to general relativity",
Ann. Phys. 10 (1960), 171–201, doi:10.1016/0003-4916(60)90021-X; H. Stephani, D. Kramer,
M. MacCallum, C. Hoenselaers, E. Herlt, *Exact Solutions of Einstein's Field Equations*, 2nd ed.
(2003), Chapter 4; G. S. Hall, *Symmetries and Curvature Structure in General Relativity*
(2004), §§7.3–7.4. -/
public theorem_wanted petrov_classification (U : Set (Fin 4 → ℝ)) (hU : IsOpen U)
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U)
    (hsymm : ∀ x ∈ U, (g x)ᵀ = g x) (hlor : ∀ x ∈ U, asIsLorentzianMatrix (g x))
    (x : Fin 4 → ℝ) (hx : x ∈ U) :
    let G := g x
    let W := asCoordWeyl g x
    Module.finrank ℂ (asSelfDualBivectors G) = 3 ∧
    ∃ Q : asSelfDualBivectors G →ₗ[ℂ] asSelfDualBivectors G,
      (∀ F : asSelfDualBivectors G, (Q F : Fin 4 → Fin 4 → ℂ) =
        asWeylBivectorMap G W (F : Fin 4 → Fin 4 → ℂ)) ∧
      LinearMap.trace ℂ (asSelfDualBivectors G) Q = 0 ∧
      (∃! i : Fin 6, asPetrovType Q i) ∧
      ((∃ a b c d, W a b c d ≠ 0) →
        (asPetrovType Q 0 ↔ asPNDPattern G W 4 ![1, 1, 1, 1]) ∧
        (asPetrovType Q 1 ↔ asPNDPattern G W 2 ![2, 2]) ∧
        (asPetrovType Q 2 ↔ asPNDPattern G W 3 ![2, 1, 1]) ∧
        (asPetrovType Q 3 ↔ asPNDPattern G W 2 ![3, 1]) ∧
        (asPetrovType Q 4 ↔ asPNDPattern G W 1 ![4]))

end WantedExt.Physics.AsymptoticStructure
