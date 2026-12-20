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

/-- **Inverting one element of a Dedekind domain with finite class group gives a principal
ideal domain.** Let $R$ be a Dedekind domain with finite ideal class group. For every finite
family of nonzero integral ideals of $R$ whose classes cover the class group, and every nonzero
$b \in R$ lying in each ideal of the family, the localization $R[1/b]$ is a domain and a principal
ideal ring. In particular, some nonzero $b$ has this property (the proof multiplies nonzero
elements of a chosen family of representatives).

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Remark 3.24, p. 55. -/
public theorem finite_ideal_class_group_single_localization_pid (R : Type*) [CommRing R]
    [IsDedekindDomain R] [Finite (ClassGroup R)] :
    (∀ {ι : Type*} [Fintype ι] (J : ι → (Ideal R)⁰),
      Function.Surjective (fun i => mk0 (J i)) → ∀ b : R, b ≠ 0 →
        (∀ i, b ∈ (J i : Ideal R)) →
          IsDomain (Localization.Away b) ∧ IsPrincipalIdealRing (Localization.Away b)) ∧
      ∃ b : R, b ≠ 0 ∧
        IsDomain (Localization.Away b) ∧ IsPrincipalIdealRing (Localization.Away b) := by
  classical
  have dom (b : R) (hb : b ≠ 0) : IsDomain (Localization.Away b) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers b)
      (Localization.Away b) (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  constructor
  · intro ι _ J h b hb mem; exact ⟨dom b hb, works J h b mem⟩
  · let := Fintype.ofFinite (ClassGroup R)
    choose J hJ using (ClassGroup.mk0_surjective (R := R))
    have ex (c : ClassGroup R) : ∃ x ∈ (J c : Ideal R), x≠0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (J c))
    choose x hx hn using ex
    have hb : ∏ c, x c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun c _ => hn c)
    refine ⟨∏ c, x c, hb, dom _ hb, ?_⟩
    apply works J (fun c => ⟨c,hJ c⟩); intro c
    obtain ⟨y,hy⟩ := Finset.dvd_prod_of_mem x (Finset.mem_univ c)
    rw [hy]; exact (J c : Ideal R).mul_mem_right _ (hx c)

end ClassGroup
