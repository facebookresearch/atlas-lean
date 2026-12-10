/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.LorentzianPolynomials

/-!
# Shared definitions for the theory of Lorentzian polynomials

Auxiliary notions used in the proof that the closure of the strictly Lorentzian polynomials is
the set of Lorentzian polynomials (Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192
(2020), Theorem 2.25):

* `bform H u v`: the bilinear form `uᵀ H v` of a real square matrix;
* `AtMostOnePos H`: the reverse Cauchy–Schwarz inequality, which for a symmetric matrix says that
  `H` has at most one positive eigenvalue;
* `StrictLorAt H u`: `uᵀ H u > 0` and `H` is negative definite on the `H`-orthogonal complement
  of `u`, which for a symmetric matrix says that `H` is nonsingular with exactly one positive
  eigenvalue;
* `dirDeriv u f`: the directional derivative `∑ i, u i ∂ᵢ f`;
* `hessAt f w`: the Hessian matrix of `f` at the point `w`;
* `shiftOp θ i j f`: the operator `(1 + θ wᵢ ∂ⱼ) f`;
* `IsRayleigh c f`: the `c`-Rayleigh property (Brändén and Huh, Definition 2.18), stated for
  iterated directional derivatives in nonnegative directions;
* `posCone`: the nonzero vectors with nonnegative entries.

It also equips `H n d` with the additive group and real vector space structures of the
homogeneous submodule.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open MvPolynomial Matrix

open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

/-- The additive group structure of `H n d`, inherited from the homogeneous submodule. -/
noncomputable instance H.instAddCommGroup (n d : ℕ) : AddCommGroup (H n d) :=
  inferInstanceAs (AddCommGroup (homogeneousSubmodule (Fin n) ℝ d))

/-- The real vector space structure of `H n d`, inherited from the homogeneous submodule. -/
noncomputable instance H.instModule (n d : ℕ) : Module ℝ (H n d) :=
  inferInstanceAs (Module ℝ (homogeneousSubmodule (Fin n) ℝ d))

variable {σ : Type*}

/-- The bilinear form `uᵀ H v` of a square matrix `H`. -/
def bform [Fintype σ] (H : Matrix σ σ ℝ) (u v : σ → ℝ) : ℝ := u ⬝ᵥ H *ᵥ v

/-- **At most one positive eigenvalue**, in reverse Cauchy–Schwarz form: whenever `uᵀ H u > 0`,
`(uᵀ H u) (vᵀ H v) ≤ (uᵀ H v)²` for every `v`. -/
def AtMostOnePos [Fintype σ] (H : Matrix σ σ ℝ) : Prop :=
  ∀ u v : σ → ℝ, 0 < bform H u u → bform H u u * bform H v v ≤ bform H u v ^ 2

/-- **Lorentzian signature witnessed at `u`**: `uᵀ H u > 0` and `vᵀ H v < 0` for every nonzero `v`
with `uᵀ H v = 0`. -/
def StrictLorAt [Fintype σ] (H : Matrix σ σ ℝ) (u : σ → ℝ) : Prop :=
  0 < bform H u u ∧ ∀ v : σ → ℝ, v ≠ 0 → bform H u v = 0 → bform H v v < 0

/-- The directional derivative `∑ i, u i ∂ᵢ f` of a polynomial. -/
noncomputable def dirDeriv [Fintype σ] (u : σ → ℝ) (f : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i, u i • pderiv i f

/-- The Hessian matrix `(∂ᵢ ∂ⱼ f (w))ᵢⱼ` of a polynomial `f` at the point `w`. -/
noncomputable def hessAt (f : MvPolynomial σ ℝ) (w : σ → ℝ) : Matrix σ σ ℝ :=
  Matrix.of fun i j => eval w (pderiv i (pderiv j f))

/-- The operator `(1 + θ wᵢ ∂ⱼ)` applied to a polynomial `f`. -/
noncomputable def shiftOp (θ : ℝ) (i j : σ) (f : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  f + θ • (X i * pderiv j f)

/-- **`c`-Rayleigh polynomials** (Brändén and Huh, Definition 2.18, with iterated directional
derivatives in nonnegative directions in place of the partial derivatives `∂^α`): `f` has
nonnegative coefficients and, for every iterated directional derivative `g` of `f` in
nonnegative directions, `g (w) ∂ᵢ ∂ⱼ g (w) ≤ c ∂ᵢ g (w) ∂ⱼ g (w)` for all indices `i, j` and all
`w` with nonnegative entries. -/
def IsRayleigh [Fintype σ] (c : ℝ) (f : MvPolynomial σ ℝ) : Prop :=
  (∀ m, 0 ≤ f.coeff m) ∧
    ∀ us : List (σ → ℝ), (∀ u ∈ us, 0 ≤ u) → ∀ (i j : σ) (w : σ → ℝ), 0 ≤ w →
      eval w (us.foldr dirDeriv f) * eval w (pderiv i (pderiv j (us.foldr dirDeriv f))) ≤
        c * (eval w (pderiv i (us.foldr dirDeriv f)) * eval w (pderiv j (us.foldr dirDeriv f)))

/-- The nonzero vectors with nonnegative entries. -/
def posCone : Set (σ → ℝ) := {w | 0 ≤ w ∧ w ≠ 0}

end MathlibExt.Combinatorics.Lorentzian
