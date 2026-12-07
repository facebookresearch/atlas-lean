/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.Group.Finsupp

/-!
# Presentation of a free abelian group of finite rank

For every natural number `n`, imposing the pairwise commutators as relators on `n` generators
presents `ℤⁿ`, with the generators mapping to the standard basis. We identify the presented
group with the free abelian group by extending the generator maps in both directions, and
then transport its universal property to `ℤⁿ`.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01
  (November 6, 2025), Chapter 2, Example 2.7(c), Proposition 2.8 and Exercise 2-2.
* Clara Löh, [*Geometric Group Theory*](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf),
  Universität Regensburg lecture notes, July 29, 2022, Example 1.2.19 (rank two).
-/

public section

open scoped commutatorElement

namespace MathlibExt.GroupTheory

/-- **Presentation of a free abelian group of finite rank.** For each `n : ℕ`, including zero,
the group on generators indexed by `Fin n` with relators `[aᵢ, aⱼ] = aᵢ aⱼ aᵢ⁻¹ aⱼ⁻¹`
for `i < j` is isomorphic to the additive group of integer-valued functions on `Fin n`
(written multiplicatively). The isomorphism sends each generator `aᵢ` to the vector with
entry `1` at `i` and `0` elsewhere. With these basis vectors, every map from `Fin n` to
an additive abelian group extends uniquely to an additive homomorphism from `ℤⁿ`.
See J. S. Milne, *Group Theory*, v4.01, Example 2.7(c) and Exercise 2-2, and Clara Löh,
*Geometric Group Theory*, July 29, 2022, Example 1.2.19 for rank two. -/
theorem exists_mulEquiv_pi_int_of_commutator_relations (n : ℕ) :
    let rels : Set (FreeGroup (Fin n)) :=
      {w | ∃ i j : Fin n, i < j ∧ w = ⁅FreeGroup.of i, FreeGroup.of j⁆}
    (∃ e : PresentedGroup rels ≃* Multiplicative (Fin n → ℤ),
      ∀ i : Fin n, e (PresentedGroup.of i) = Multiplicative.ofAdd (Pi.single i 1)) ∧
    ∀ (A : Type*) [AddCommGroup A] (f : Fin n → A),
      ∃! g : (Fin n → ℤ) →+ A, ∀ i : Fin n, g (Pi.single i 1) = f i := by
  intro rels
  let P := PresentedGroup rels
  let gen : Fin n → P := PresentedGroup.of
  have hcomm (i j : Fin n) (hij : i < j) : Commute (gen i) (gen j) := by
    apply commutatorElement_eq_one_iff_commute.mp
    have hm : ⁅FreeGroup.of i, FreeGroup.of j⁆ ∈ rels := ⟨i, j, hij, rfl⟩
    change ⁅PresentedGroup.mk rels (FreeGroup.of i), PresentedGroup.mk rels (FreeGroup.of j)⁆ = 1
    rw [← map_commutatorElement]
    exact PresentedGroup.one_of_mem hm
  have hpair : (Set.range gen).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rcases lt_or_gt_of_ne (fun hij => h (congrArg gen hij)) with hij | hji
    · exact hcomm i j hij
    · exact (hcomm j i hji).symm
  let _ : IsMulCommutative (⊤ : Subgroup P) :=
    PresentedGroup.closure_range_of rels ▸ Subgroup.isMulCommutative_closure hpair
  let _ : CommGroup P :=
    { (inferInstance : Group P) with
      mul_comm := fun x y => setLike_mul_comm (Subgroup.mem_top x) (Subgroup.mem_top y) }
  let F := FreeAbelianGroup (Fin n)
  let basis : Fin n → Multiplicative F := fun i => Multiplicative.ofAdd (FreeAbelianGroup.of i)
  have hrels : ∀ w ∈ rels, FreeGroup.lift basis w = 1 := by
    rintro _ ⟨i, j, -, rfl⟩
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  let toFree : P →* Multiplicative F := PresentedGroup.toGroup hrels
  let fromFree : Multiplicative F →* P :=
    AddMonoidHom.toMultiplicativeLeft (FreeAbelianGroup.lift (Additive.ofMul ∘ gen))
  have hto (i : Fin n) : toFree (gen i) = basis i := PresentedGroup.toGroup.of hrels
  have hfrom (i : Fin n) : fromFree (basis i) = gen i :=
    FreeAbelianGroup.lift_apply_of (Additive.ofMul ∘ gen) i
  have hleft : fromFree.comp toFree = MonoidHom.id P := by
    apply PresentedGroup.ext
    intro i
    change fromFree (toFree (gen i)) = gen i
    rw [hto, hfrom]
  have hright : toFree.comp fromFree = MonoidHom.id (Multiplicative F) := by
    apply MonoidHom.toAdditiveRight.injective
    apply FreeAbelianGroup.lift_ext
    intro i
    change toFree (fromFree (basis i)) = basis i
    rw [hfrom, hto]
  let e : P ≃* Multiplicative F :=
    { toFun := toFree
      invFun := fromFree
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright
      map_mul' := toFree.map_mul }
  let coords : F ≃+ (Fin n → ℤ) :=
    (FreeAbelianGroup.equivFinsupp (Fin n)).trans Finsupp.addEquivFunOnFinite
  have hcoords (i : Fin n) : coords (FreeAbelianGroup.of i) = Pi.single i 1 := by
    change (⇑(FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of i)) : Fin n → ℤ) = Pi.single i 1
    rw [FreeAbelianGroup.toFinsupp_of, Finsupp.single_eq_pi_single]
  refine ⟨⟨e.trans (AddEquiv.toMultiplicative coords), ?_⟩, ?_⟩
  · intro i
    change Multiplicative.ofAdd (coords (toFree (gen i)).toAdd) = _
    rw [hto]
    exact congrArg Multiplicative.ofAdd (hcoords i)
  · intro A _ f
    let lift := FreeAbelianGroup.lift f
    refine ⟨lift.comp coords.symm.toAddMonoidHom, ?_, ?_⟩
    · intro i
      change lift (coords.symm (Pi.single i 1)) = f i
      rw [← hcoords, AddEquiv.symm_apply_apply]
      exact FreeAbelianGroup.lift_apply_of f i
    · intro g hg
      have heq : g.comp coords.toAddMonoidHom = lift := by
        apply FreeAbelianGroup.lift_ext
        intro i
        change g (coords (FreeAbelianGroup.of i)) = lift (FreeAbelianGroup.of i)
        rw [hcoords, hg]
        exact (FreeAbelianGroup.lift_apply_of f i).symm
      apply AddMonoidHom.ext
      intro v
      simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
        using DFunLike.congr_fun heq (coords.symm v)

end MathlibExt.GroupTheory
