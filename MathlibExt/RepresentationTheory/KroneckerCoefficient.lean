/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.CharacterInnerProduct
public import MathlibExt.RepresentationTheory.TabloidSpecht
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Kronecker coefficients of the symmetric group

Diagrams with `n` cells give representations of the same symmetric group by labeling each
set of cells with `Fin n`. The Kronecker coefficient is the dimension of the intertwiners
from the third Specht representation to the tensor product of the first two. The character
sum proves that the coefficient is independent of each of the three labelings and symmetric
in the three diagrams. The multiplicity interpretation uses irreducibility of the target.
The Schur–Weyl interpretation and applications to orbit closures are not addressed here.

Source: Peter Bürgisser, Christian Ikenmeyer, and Greta Panova, *No occurrence obstructions
in geometric complexity theory*, <https://arxiv.org/abs/1604.06431v3>, §1 (p. 3).
-/

@[expose] public noncomputable section

open scoped BigOperators Nat
open Equiv Representation TabloidSpecht

namespace CharacterTheory

/-- The Kronecker coefficient of three `n`-cell diagrams is the dimension over `ℂ` of
`Sₙ`-equivariant maps from the Specht space of `ν` to the tensor product of the Specht spaces
of `α` and `μ`. Each Specht action is transported to `Sₙ` by its specified labeling. -/
def kroneckerCoefficient {n : ℕ} {α μ ν : YoungDiagram}
    (eα : Fin n ≃ Cell α) (eμ : Fin n ≃ Cell μ) (eν : Fin n ≃ Cell ν) : ℕ :=
  intertwiningRank (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ))

/-- If the target Specht representation is irreducible, its Kronecker coefficient is its
multiplicity in the diagonal tensor product of the two source Specht representations. -/
theorem kroneckerCoefficient_eq_multiplicity {n : ℕ} {α μ ν : YoungDiagram}
    (eα : Fin n ≃ Cell α) (eμ : Fin n ≃ Cell μ) (eν : Fin n ≃ Cell ν)
    [IsIrreducible (relabel ν eν)] :
    kroneckerCoefficient eα eμ eν =
      irrepMultiplicity (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ)) := rfl

private theorem character_perm_inv {α V : Type*} [Finite α]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Perm α) V) (p : Perm α) :
    ρ.character p⁻¹ = ρ.character p := by
  classical
  let _ := Fintype.ofFinite α
  have h : IsConj p p⁻¹ := Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv p).symm
  obtain ⟨q, hq⟩ := isConj_iff.mp h
  rw [← hq, Representation.char_conj]

/-- The complex cast of the Kronecker coefficient is the average over `Sₙ` of the product
of the three Specht characters. The inverse in the usual character inner product can be
omitted because every permutation is conjugate to its inverse. -/
theorem kroneckerCoefficient_eq_character_sum {n : ℕ} {α μ ν : YoungDiagram}
    (eα : Fin n ≃ Cell α) (eμ : Fin n ≃ Cell μ) (eν : Fin n ≃ Cell ν) :
    (kroneckerCoefficient eα eμ eν : ℂ) =
      ((n ! : ℕ) : ℂ)⁻¹ * ∑ p : Perm (Fin n),
        (relabel α eα).character p * (relabel μ eμ).character p * (relabel ν eν).character p := by
  rw [kroneckerCoefficient, intertwiningRank_eq_charInner, charInner_character_eq_sum_inv]
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    Representation.char_tensor, Pi.mul_apply, character_perm_inv]

private theorem relabel_character_eq {A : Type*} (α : YoungDiagram) (e f : A ≃ Cell α)
    (p : Perm A) : (relabel α e).character p = (relabel α f).character p := by
  change (spechtRepresentation α).character (e.permCongrHom p) =
    (spechtRepresentation α).character (f.permCongrHom p)
  let q : Perm (Cell α) := e.symm.trans f
  have h : f.permCongrHom p = q * e.permCongrHom p * q⁻¹ := by
    apply Equiv.ext
    intro x
    change f (p (f.symm x)) = q (e (p (e.symm (q.symm x))))
    simp [q]
  rw [h, Representation.char_conj]

/-- Independently changing the labels of any of the three diagrams does not change the
Kronecker coefficient. -/
theorem kroneckerCoefficient_eq_of_relabel {n : ℕ} {α μ ν : YoungDiagram}
    (eα fα : Fin n ≃ Cell α) (eμ fμ : Fin n ≃ Cell μ) (eν fν : Fin n ≃ Cell ν) :
    kroneckerCoefficient eα eμ eν = kroneckerCoefficient fα fμ fν := by
  apply Nat.cast_injective (R := ℂ)
  rw [kroneckerCoefficient_eq_character_sum, kroneckerCoefficient_eq_character_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [relabel_character_eq α eα fα, relabel_character_eq μ eμ fμ, relabel_character_eq ν eν fν]

/-- Swapping the first two diagrams leaves the Kronecker coefficient unchanged. -/
theorem kroneckerCoefficient_swap_left {n : ℕ} {α μ ν : YoungDiagram}
    (eα : Fin n ≃ Cell α) (eμ : Fin n ≃ Cell μ) (eν : Fin n ≃ Cell ν) :
    kroneckerCoefficient eα eμ eν = kroneckerCoefficient eμ eα eν := by
  apply Nat.cast_injective (R := ℂ)
  rw [kroneckerCoefficient_eq_character_sum, kroneckerCoefficient_eq_character_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_comm ((relabel α eα).character p) ((relabel μ eμ).character p)]

/-- Swapping the second and third diagrams leaves the Kronecker coefficient unchanged. -/
theorem kroneckerCoefficient_swap_right {n : ℕ} {α μ ν : YoungDiagram}
    (eα : Fin n ≃ Cell α) (eμ : Fin n ≃ Cell μ) (eν : Fin n ≃ Cell ν) :
    kroneckerCoefficient eα eμ eν = kroneckerCoefficient eα eν eμ := by
  apply Nat.cast_injective (R := ℂ)
  rw [kroneckerCoefficient_eq_character_sum, kroneckerCoefficient_eq_character_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_right_comm]

end CharacterTheory

end
