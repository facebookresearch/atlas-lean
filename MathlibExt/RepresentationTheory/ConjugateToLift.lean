/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.BrauerNesbitt
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RepresentationTheory.Maschke

/-!
# Conjugating a representation to a lift with the same characteristic polynomials

* `MetaMathlibExt.ConjugateToLift.exists_conj_map_eq`: for a finite group `H` whose order is
  invertible in the residue field `k` of a local ring `𝒪`, a homomorphism `σ : H →* GL n 𝒪` whose
  reduction has, at every element, the characteristic polynomial of `r : H →* GL n k` is conjugate
  in `GL n 𝒪` to a homomorphism whose reduction is `r`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §8.6, p. 526.
-/

@[expose] public section

open Matrix

namespace MetaMathlibExt.ConjugateToLift

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Conjugating a representation to a lift with the same characteristic polynomials.** Let `H`
be a finite group, `𝒪` a commutative local ring with residue field `k` in which `|H|` is
invertible, and `σ : H →* GL n 𝒪` and `r : H →* GL n k` homomorphisms; write `σ̄(h)` for the
reduction of `σ(h)` modulo the maximal ideal of `𝒪`. Suppose that `det(T - σ̄(h)) = det(T - r(h))`
for every `h ∈ H`. Then there is `P ∈ GL n 𝒪` such that the reduction of `P σ(h) P⁻¹` is `r(h)` for
every `h ∈ H`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.6, p. 526 (states, "par un argument standard", that the identity
representation of the group G_l there, of order prime to l, into GL₂(F_l) is the reduction of a
representation into GL₂ over the ring of the valuation λ); the source does not state this
conjugation statement. -/
theorem exists_conj_map_eq {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] {H : Type*} [Group H]
    [Finite H] (hH : IsUnit (Nat.card H : IsLocalRing.ResidueField 𝒪))
    (σ : H →* GL n 𝒪) (r : H →* GL n (IsLocalRing.ResidueField 𝒪))
    (h : ∀ x : H, ((GeneralLinearGroup.map (IsLocalRing.residue 𝒪) (σ x) :
      GL n (IsLocalRing.ResidueField 𝒪)) : Matrix n n (IsLocalRing.ResidueField 𝒪)).charpoly =
        (r x : Matrix n n (IsLocalRing.ResidueField 𝒪)).charpoly) :
    ∃ P : GL n 𝒪, ∀ x : H,
      GeneralLinearGroup.map (IsLocalRing.residue 𝒪) (P * σ x * P⁻¹) = r x := by
  classical
  -- the reduction map `GL n 𝒪 → GL n k`
  let red : GL n 𝒪 →* GL n (IsLocalRing.ResidueField 𝒪) :=
    GeneralLinearGroup.map (IsLocalRing.residue 𝒪)
  -- Maschke: as `|H|` is invertible in `k`, the representations of `H` over `k` are semisimple
  have : NeZero (Nat.card H : IsLocalRing.ResidueField 𝒪) := ⟨hH.ne_zero⟩
  -- Brauer–Nesbitt: `r(h) = Q σ̄(h) Q⁻¹` for some `Q ∈ GL n k`
  obtain ⟨Q, hQ⟩ := GeneralLinearGroup.exists_conj_eq_of_charpolyRev_eq (red.comp σ) r
    (fun x => by
      rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly]
      exact congrArg Polynomial.reverse (h x))
  -- a matrix over `𝒪` reducing to `Q`, entry by entry
  let P₀ : Matrix n n 𝒪 := Matrix.of fun i j =>
    Function.surjInv IsLocalRing.residue_surjective ((Q : Matrix n n _) i j)
  have hP₀ : P₀.map (IsLocalRing.residue 𝒪) = (Q : Matrix n n _) := by
    ext i j
    exact Function.surjInv_eq IsLocalRing.residue_surjective _
  -- its determinant reduces to the unit `det Q` of `k`, so it is a unit of the local ring `𝒪`
  have hdet : IsUnit P₀.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, hP₀]
    exact (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit |>.ne_zero
  let P : GL n 𝒪 := Matrix.nonsingInvUnit P₀ hdet
  have hP : red P = Q := by
    ext i j
    change (P₀.map (IsLocalRing.residue 𝒪)) i j = _
    rw [hP₀]
  refine ⟨P, fun x => ?_⟩
  rw [map_mul, map_mul, map_inv, hP, hQ x]
  rfl

end MetaMathlibExt.ConjugateToLift
