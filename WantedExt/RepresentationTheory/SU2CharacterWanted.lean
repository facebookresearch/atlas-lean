/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.GroupTheory.SU2Conjugacy
public import MathlibExt.GroupTheory.SU2Longitude

@[expose] public section

namespace WantedExt.RepresentationTheory.SU2CharacterWanted

open scoped BigOperators

/-- **The SU(2) character at eigenangle θ.** Let $n \ge 0$ and let $\rho$ be the
representation of $\mathrm{SU}(2)$ on $V_n=\operatorname{Sym}^n(\mathbb C^2)$ extending
the defining action: on pure symmetric tensors,
$\rho(a)(v_1\odot\cdots\odot v_n)=(av_1)\odot\cdots\odot(av_n)$.
For $g\in\mathrm{SU}(2)$ and $\theta\in\mathbb R$, suppose $g$ has the same
characteristic polynomial as $\operatorname{diag}(e^{i\theta},e^{-i\theta})$, that is,
these are its eigenvalues counted with algebraic multiplicity. Then
$\chi_n(g)=\sum_{j=0}^n e^{i(n-2j)\theta}$, where $\chi_n=\rho.\mathrm{character}$.
If $\sin\theta\ne0$, this value also equals
$\sin((n+1)\theta)/\sin\theta$, regarded as a complex number.
The sum has no restriction on $\sin\theta$ and applies at both central matrices.

Source: C. Teleman, [*Representation Theory*]
(https://math.berkeley.edu/~teleman/math/RepThry.pdf), Lent 2005,
§20.5, pp. 48–49; §21, Theorem 21.1, p. 50; and the quotient in its proof, p. 51.
-/
public theorem_wanted su2_character (n : ℕ)
    (ρ : Representation ℂ ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (SymmetricPower ℂ (Fin n) (Fin 2 → ℂ)))
    (hρ : ∀ (a : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)) (v : Fin n → Fin 2 → ℂ),
      ρ a (SymmetricPower.tprod ℂ v) =
        SymmetricPower.tprod ℂ (fun i => Matrix.mulVec a.val (v i)))
    (g : ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)) (θ : ℝ)
    (hθ : Matrix.charpoly g.val =
      Matrix.charpoly (MathlibExt.GroupTheory.SU2Longitude.diagRotation θ)) :
    ρ.character g = ∑ j ∈ Finset.range (n + 1),
      Complex.exp (((((n : ℝ) - 2 * (j : ℝ)) * θ : ℝ) : ℂ) * Complex.I) ∧
    (Real.sin θ ≠ 0 →
      ρ.character g = ((Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ : ℝ) : ℂ))

end WantedExt.RepresentationTheory.SU2CharacterWanted
