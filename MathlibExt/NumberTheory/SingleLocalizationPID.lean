/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic

/-!
# Making a Dedekind domain principal by inverting one element

## References

* J. S. Milne, *Algebraic Number Theory*, Remark 3.24.
-/

open scoped nonZeroDivisors
namespace ClassGroup

private lemma works {R : Type*} [CommRing R] [IsDedekindDomain R] {ι : Type*}
    (J : ι → (Ideal R)⁰) (covers : Function.Surjective (fun i => mk0 (J i)))
      (b : R) (mem : ∀ i, b ∈ (J i : Ideal R)) : IsPrincipalIdealRing (Localization.Away b) := by
    let S := Localization.Away b; let f := algebraMap R S
    constructor; intro I; let A := Ideal.comap f I
    have e : Ideal.map f A=I := IsLocalization.map_under (Submonoid.powers b) S I
    by_cases hA : A=0
    · rw [←e]; change Submodule.IsPrincipal (Ideal.map f A); rw [show A=⊥ from hA,Ideal.map_bot]
      exact ⟨⟨0,by simp⟩⟩
    let a : (Ideal R)⁰ := ⟨A,mem_nonZeroDivisors_of_ne_zero hA⟩
    obtain ⟨j,hj⟩ := covers (mk0 a)⁻¹
    obtain ⟨x,_,hx⟩ := mk0_eq_mk0_inv_iff.mp hj
    have top : Ideal.map f (J j : Ideal R)=⊤ := Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem f (mem j)) (IsLocalization.Away.algebraMap_isUnit b)
    have H := congrArg (Ideal.map f) hx
    rw [Ideal.map_mul,top,Ideal.top_mul,Ideal.map_span,Set.image_singleton] at H
    exact ⟨⟨f x,by change I=_; rw [←e]; exact H⟩⟩

/-- **One localization makes every ideal of a Dedekind domain with finite class group principal.**
Any nonzero element common to a finite family of integral ideals representing all classes
works. Such elements exist: take a product of nonzero elements, one from each ideal.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Remark 3.24, p. 55. The formulation for an arbitrary chosen family of representatives
makes the choice criterion explicit. -/
public theorem finite_ideal_class_group_single_localization_pid (R : Type*) [CommRing R]
    [IsDedekindDomain R] [Finite (ClassGroup R)] :
    (∀ {ι : Type*} [Fintype ι] (J : ι → (Ideal R)⁰),
      Function.Surjective (fun i => mk0 (J i)) → ∀ b : R, b ≠ 0 →
        (∀ i, b ∈ (J i : Ideal R)) → IsPrincipalIdealRing (Localization.Away b)) ∧
      ∃ b : R, b ≠ 0 ∧ IsPrincipalIdealRing (Localization.Away b) := by
  classical
  constructor
  · intro ι _ J h b _ mem; exact works J h b mem
  · let := Fintype.ofFinite (ClassGroup R)
    choose J hJ using (ClassGroup.mk0_surjective (R := R))
    have ex (c : ClassGroup R) : ∃ x ∈ (J c : Ideal R), x≠0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (J c))
    choose x hx hn using ex
    refine ⟨∏ c, x c,Finset.prod_ne_zero_iff.mpr (fun c _ => hn c),?_⟩
    apply works J (fun c => ⟨c,hJ c⟩); intro c
    obtain ⟨y,hy⟩ := Finset.dvd_prod_of_mem x (Finset.mem_univ c)
    rw [hy]; exact (J c : Ideal R).mul_mem_right _ (hx c)

end ClassGroup
