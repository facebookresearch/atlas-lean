/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic

/-!
# Principalization by adjoining radicals and the degree of a principalizing extension

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 4-5.
-/

open Module Ideal IntermediateField Polynomial
open scoped NumberField IntermediateField nonZeroDivisors
namespace NumberField
universe u v
variable (K : Type u) [Field K] [NumberField K]
private lemma lower (M : Type v) [Field M] [NumberField M] [Algebra K M]
    (kill : ClassGroup.extendedHom (𝓞 K) (𝓞 M) = 1) :
    Monoid.exponent (ClassGroup (𝓞 K)) ∣ finrank K M := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have h := DFunLike.congr_fun kill (ClassGroup.mk0 I)
  rw [ClassGroup.extendedHom_mk0, MonoidHom.one_apply] at h
  obtain ⟨a, eq⟩ := ((ClassGroup.mk0_eq_one_iff _).mp h).principal
  have n := congrArg (Ideal.relNorm (𝓞 K)) eq
  change Ideal.relNorm (𝓞 K) (I.val.map _) = Ideal.relNorm (𝓞 K) (Ideal.span { a }) at n
  rw [Ideal.relNorm_algebraMap, Ideal.relNorm_singleton, ←
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 M) M] at n
  rw [← map_pow]; exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨_, n⟩

omit [NumberField K] in
private lemma dimSup {ι : Type*} {L : Type*} [Field L] [Algebra K L]
    (S : ι → IntermediateField K L) (d : ι → ℕ) (ds : ∀ i, finrank K (S i) ≤ d i)
    (s : Finset ι) : finrank K ↥(s.sup S) ≤ ∏ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => change finrank K ↥(⊥ : IntermediateField K L) ≤ _; simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.prod_insert hi]
    exact (IntermediateField.finrank_sup_le ..).trans (Nat.mul_le_mul (ds i) ih)

private lemma powCancel {R : Type*} [CommRing R] [IsDedekindDomain R] {A B : Ideal R}
    {n : ℕ} (hn : n ≠ 0) (eq : A ^ n = B ^ n) : A = B := by
  apply le_antisymm <;>
    rw [← Ideal.dvd_iff_le, ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn, eq]

private lemma cyclicCoords {ι : Type*} [Finite ι] [DecidableEq ι] (d : ι → ℕ)
    [∀ i, NeZero (d i)] {G H : Type*} [CommGroup G] [CommGroup H]
    (E : G ≃* ((i : ι) → Multiplicative (ZMod (d i)))) (f : G →* H) (c : ι → G)
    (hc : ∀ i, E (c i) = Pi.mulSingle i (Multiplicative.ofAdd 1))
    (kill : ∀ i, f (c i) = 1) : f = 1 := by
  let fi := Fintype.ofFinite ι
  ext g
  let n (i : ι) := ((E g i).toAdd).val
  have eq : g = ∏ i, c i ^ n i := by
    apply E.injective; ext i
    rw [map_prod, Finset.prod_apply]; simp_rw [map_pow, hc, Pi.pow_apply]
    rw [Finset.prod_eq_single i]
    · change _ = ((Pi.mulSingle i (Multiplicative.ofAdd 1) :
          (j : ι) → Multiplicative (ZMod (d j))) i) ^ n i
      rw [Pi.mulSingle_eq_same]; apply Multiplicative.toAdd.injective
      change _ = n i • (1 : ZMod (d i)); simp [n]; rfl
    · intro j _ ne; rw [Pi.mulSingle_eq_of_ne ne.symm, one_pow]
    · simp
  rw [eq, map_prod]; simp [kill]

private lemma construct :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L),
      (finrank K L ≤ classNumber K ∧ ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1) ∧
        ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (I : ι → (Ideal (𝓞 K))⁰) (a : ι → 𝓞 K) (r
          : ι → 𝓞 L),
          (∏ i, d i) = classNumber K ∧
            (∀ i, (I i).val ^ d i = Ideal.span {a i}) ∧
              (∀ i,
                  r i ^ d i = algebraMap (𝓞 K) (𝓞 L) (a i) ∧
                    (I i).val.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {r i}) ∧
                L = ⨆ i, K⟮((r i : L) : AlgebraicClosure K)⟯ := by
  classical
  obtain ⟨ι, fi, d, hd, ⟨E⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (ClassGroup (𝓞 K))
  let nz (i) : NeZero (d i) := ⟨by have := hd i; omega⟩
  let c (i) := E.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))
  have hc i : E (c i) = Pi.mulSingle i (Multiplicative.ofAdd 1) := E.apply_symm_apply _
  have ord (i) : c i ^ d i = 1 := by
    apply E.injective; rw [map_one, map_pow, hc]; ext j; by_cases eq : j = i
    · subst j; rw [Pi.pow_apply, Pi.mulSingle_eq_same]
      change (d i) • (1 : ZMod (d i)) = 0; simp
    · simp [Pi.mulSingle_eq_of_ne eq]
  choose I hI using fun i => ClassGroup.mk0_surjective (c i)
  have pri i : ((I i).val ^ d i).IsPrincipal :=
    (ClassGroup.mk0_eq_one_iff ((I i) ^ d i).prop).mp
      (by change ClassGroup.mk0 ((I i) ^ d i) = 1; rw [map_pow, hI, ord])
  choose a ha using fun i => (pri i).principal
  let C := AlgebraicClosure K
  choose t ht using fun i =>
    IsAlgClosed.exists_pow_nat_eq (algebraMap K C ((a i) : K))
      (by have := hd i; omega : 0 < d i)
  let S (i) := K⟮t i⟯
  let pol (i) : K[X] := X ^ (d i) - Polynomial.C ((a i) : K)
  have root (i) : aeval (t i) (pol i) = 0 := by simp [pol, ht]
  have mon i : (pol i).Monic := monic_X_pow_sub_C _ (NeZero.ne (d i))
  have it i : IsIntegral K (t i) := ⟨_, mon i, root i⟩
  let fs i : FiniteDimensional K (S i) := adjoin.finiteDimensional (it i)
  let L := ⨆ i, S i
  let fd : FiniteDimensional K L := IntermediateField.finiteDimensional_iSup_of_finite
  let nf : NumberField L := of_module_finite K L
  have dt i : finrank K (S i) ≤ d i := by
    rw [show finrank K (S i) = (minpoly K (t i)).natDegree from adjoin.finrank (it i)]
    exact
      (natDegree_le_of_dvd (minpoly.dvd K _ (root i)) (mon i).ne_zero).trans_eq
        (natDegree_X_pow_sub_C _)
  have dl := dimSup K S d dt Finset.univ
  have card : (∏ i, d i) = classNumber K := by
    have eq := Nat.card_congr E.toEquiv; rw [Nat.card_pi] at eq
    change _ = Fintype.card (ClassGroup (𝓞 K)); rw [← Nat.card_eq_fintype_card, eq]
    apply Finset.prod_congr rfl
    intro i _; exact (Nat.card_zmod (d i)).symm
  let w (i) : L := ⟨t i, (le_iSup S i) (mem_adjoin_simple_self K (t i))⟩
  have wp i : w i ^ d i = algebraMap K L ((a i) : K) := Subtype.ext (ht i)
  let r (i) : 𝓞 L :=
    ⟨w i,
      IsIntegral.of_pow (Nat.pos_of_ne_zero (NeZero.ne (d i)))
        (wp i ▸ ((a i).property.map (IsScalarTower.toAlgHom ℤ K L)))⟩
  have rp i : r i ^ d i = algebraMap (𝓞 K) (𝓞 L) (a i) := Subtype.ext (wp i)
  have e i : (I i).val.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {r i} := by
    apply powCancel (NeZero.ne (d i))
    rw [← Ideal.map_pow, ha, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_pow, rp]
  have kill :=
    cyclicCoords d E (ClassGroup.extendedHom (𝓞 K) (𝓞 L)) c hc
      (by
        intro i; rw [← hI, ClassGroup.extendedHom_mk0]
        exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨_, e i⟩)
  refine ⟨L, fd, ⟨?_, kill⟩, ι, fi, d, I, a, r, card, ha, fun i => ⟨rp i, e i⟩, rfl⟩
  have eqL : Finset.univ.sup S = L :=
    le_antisymm (Finset.sup_le (fun i _ => le_iSup S i))
      (iSup_le fun i => Finset.le_sup (Finset.mem_univ i))
  rwa [eqL, card] at dl

/-- **Radicals principalize all ideal classes in degree at most the class number.**
Let $K$ be a number field with class number $h$. There are ideals $\mathfrak a_1,\dots,\mathfrak
a_r$ and integers $d_i$ with $\prod d_i=h$ and $\mathfrak a_i^{d_i}=(a_i)$, such that in
$L=K(a_1^{1/d_1},\dots,a_r^{1/d_r})$, of degree at most $h$, each $\mathfrak a_i\mathcal O_L$ is
generated by $a_i^{1/d_i}$ and every ideal of $K$ becomes principal. If every ideal of $K$ becomes
principal in a finite extension $M$, the exponent of the class group divides $[M:K]$; for a cyclic
class group the least such degree is $h$.

Source: posed as an exercise in J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Exercise 4-5, p. 83, with Milne's solution on p. 155.
The radical construction and its degree bound are in J. S. Milne, *Class Field Theory*, v4.03,
Chapter V, Remark 3.20, p. 163: a cyclic decomposition of the class group gives the radicals to
adjoin, and the resulting extension has degree dividing the class number. The divisibility of
$[M:K]$ by the class-group exponent and the cyclic minimum are derived here.
-/
public theorem ideal_class_radical_principalization_degree_bound :
    (∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L),
        (finrank K L ≤ classNumber K ∧ ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1) ∧
          ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (I : ι → (Ideal (𝓞 K))⁰) (a : ι → 𝓞 K)
            (r : ι → 𝓞 L),
            (∏ i, d i) = classNumber K ∧
              (∀ i, (I i).val ^ d i = Ideal.span {a i}) ∧
                (∀ i,
                    r i ^ d i = algebraMap (𝓞 K) (𝓞 L) (a i) ∧
                      (I i).val.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {r i}) ∧
                  L = ⨆ i, K⟮((r i : L) : AlgebraicClosure K)⟯) ∧
      (∀ (M : Type v) [Field M] [NumberField M] [Algebra K M],
          ClassGroup.extendedHom (𝓞 K) (𝓞 M) = 1 →
            Monoid.exponent (ClassGroup (𝓞 K)) ∣ finrank K M) ∧
        (IsCyclic (ClassGroup (𝓞 K)) →
          IsLeast
            {n : ℕ |
              ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ :
                FiniteDimensional K L),
                ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1 ∧ finrank K L = n}
            (classNumber K)) := by
  refine ⟨construct K, fun M _ _ _ => lower K M, ?_⟩; intro cyc
  have exp : Monoid.exponent (ClassGroup (𝓞 K)) = classNumber K :=
    IsCyclic.exponent_eq_card.trans Nat.card_eq_fintype_card
  have bound (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (h : ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1) : classNumber K ≤ finrank K L := by
    let nf : NumberField L := of_module_finite K L
    exact Nat.le_of_dvd Module.finrank_pos (exp ▸ lower K L h)
  obtain ⟨L, fd, ⟨le, h⟩, _⟩ := construct K
  exact ⟨⟨L, fd, h, le.antisymm (bound L h)⟩, fun n ⟨T, ft, kt, e⟩ => e ▸ bound T kt⟩


end NumberField
