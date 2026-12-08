/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RepresentationTheory.Intertwining
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.SpecialCases

/-! # Singlet and octet color components of a quark–antiquark pair -/

namespace WantedExt.Physics

open scoped Matrix TensorProduct

/-- At fixed external coordinates, the three-color quark–antiquark representation of `SU(3)`
decomposes as `3 ⊗ conjugate 3 = 1 ⊕ 8`. The antiquark is represented by the complex linear dual
of the fundamental representation, which for this unitary group realizes the conjugate
representation. The canonical tensor-to-matrix map sends `v ⊗ φ` to the endomorphism
`w ↦ φ(w) v`.

Use the standard Gell-Mann matrices `λᵃ`, with `Tᵃ = λᵃ / 2` and `T_F = 1/2`. Then
`tr(Tᵃ Tᵇ) = T_F δᵃᵇ`. For complex color amplitudes `S` and `O : Fin 8 → ℂ`, the normalized
components are `S I₃ / √3` and `∑ a, Oᵃ Tᵃ / √T_F`. They lie respectively in the scalar line
and the traceless subspace, which are complementary and have complex dimensions one and eight.
Their squared Hilbert–Schmidt norms are `conj(S) S` and `∑ a, conj(Oᵃ) Oᵃ`, and the components are
orthogonal. The representation equivalence gives a unique expansion with these amplitudes;
the singlet action is trivial and the octet action is matrix conjugation on the traceless
component. The indices count color dimensions, not flavors.

Sources: D. Tong, *The Standard Model*, §3.1.4, Eq. (3.25),
https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf;
N. Brambilla, A. Pineda, J. Soto and A. Vairo, *Effective-field theories for heavy quarkonium*,
Eqs. (48) and (59), https://arxiv.org/pdf/hep-ph/0410047v2. -/
public theorem_wanted singlet_octet_color_components :
    let V := Fin 3 → ℂ
    let A := Matrix (Fin 3) (Fin 3) ℂ
    let G := Matrix.specialUnitaryGroup (Fin 3) ℂ
    let T_F : ℝ := 1 / 2
    let T : Fin 8 → A := fun a => (1 / 2 : ℂ) •
      (SULieAlgebra.gellMannMatrices (SULieAlgebra.GellMannIndex.equivThree.symm a)).1
    let singlet : ℂ → A := fun S => (S / (Real.sqrt 3 : ℂ)) • 1
    let octet : (Fin 8 → ℂ) → A := fun O =>
      ∑ a, (O a / (Real.sqrt T_F : ℂ)) • T a
    let L := Submodule.span ℂ ({1} : Set A)
    let K := LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)
    let ρ : Representation ℂ G V :=
      Matrix.toLinAlgEquiv'.toMonoidHom.comp (Matrix.specialUnitaryGroup (Fin 3) ℂ).subtype
    let pairMatrix : (V ⊗[ℂ] Module.Dual ℂ V) ≃ₗ[ℂ] A :=
      ((TensorProduct.comm ℂ V (Module.Dual ℂ V)).trans
        (dualTensorHomEquiv ℂ V V)).trans LinearMap.toMatrix'
    (∀ a b : Fin 8, Matrix.trace (T a * T b) = if a = b then (T_F : ℂ) else 0) ∧
    (∀ (S : ℂ) (O : Fin 8 → ℂ), singlet S ∈ L ∧ octet O ∈ K) ∧
    (IsCompl L K ∧ Module.finrank ℂ L = 1 ∧ Module.finrank ℂ K = 8) ∧
    (∀ (S : ℂ) (O : Fin 8 → ℂ),
      Matrix.trace ((singlet S)ᴴ * singlet S) = star S * S ∧
      Matrix.trace ((octet O)ᴴ * octet O) = (∑ a, star (O a) * O a) ∧
      Matrix.trace ((singlet S)ᴴ * octet O) = 0) ∧
    (∃ σ : Representation ℂ G (Fin 8 → ℂ),
      ∃ e : Representation.Equiv (ρ.tprod ρ.dual) ((Representation.trivial ℂ G ℂ).prod σ),
        (∀ (S : ℂ) (O : Fin 8 → ℂ), pairMatrix (e.symm (S, O)) = singlet S + octet O) ∧
        (∀ (U : G) (O : Fin 8 → ℂ),
          octet (σ U O) = (U : A) * octet O * (↑U⁻¹ : A)))

end WantedExt.Physics
