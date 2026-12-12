/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# A quartic with Klein four Galois group

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 4.12.
-/

namespace IntermediateField
open Polynomial
open scoped IntermediateField

private lemma shape2 {f : ℤ[X]} (hf : f.Monic) (h : f.natDegree = 2) (x : ℤ) :
    f.eval x = x^2+f.coeff 1*x+f.coeff 0 := by
  have E := eval_eq_sum_range' (p := f) (n := 3) (by omega) x
  have c : f.coeff 2=1 := by rw [←h,coeff_natDegree,hf.leadingCoeff]
  simpa [Finset.sum_range_succ,c,add_comm,add_left_comm] using E

private lemma irrKlein : Irreducible (X^4-10*X^2+4 : ℚ[X]) := by
  let f : ℤ[X] := X^4-10*X^2+4
  have hm : f.Monic := by dsimp [f]; monicity!
  have nd : f.natDegree=4 := by dsimp [f]; compute_degree!
  have hirr : Irreducible f := by
    apply hm.irreducible_iff_natDegree'.mpr; refine ⟨fun e => by simp [e] at nd,?_⟩
    intro u v mu mv eqn h; rw [Finset.mem_Ioc,nd] at h; have dg := mu.natDegree_mul mv
    rw [eqn,nd] at dg
    have H (x : ℤ) : u.eval x * v.eval x = x^4-10*x^2+4 := by
      simpa [f] using congrArg (eval x) eqn
    have vv : v.natDegree=1 ∨ v.natDegree=2 := by have := h.1; have := h.2; omega
    rcases vv with v1|v2
    · let x := -v.coeff 0
      have root : v.eval x=0 := by nth_rw 1 [mv.eq_X_add_C v1]; simp [x]
      have hx := H x; rw [root,mul_zero] at hx
      have no : ∀ y : ZMod 8, 0 ≠ y^4-10*y^2+4 := by decide
      exact no x (by simpa using congrArg (Int.castRingHom (ZMod 8)) hx)
    · have u2 : u.natDegree=2 := by omega
      let a := u.coeff 1; let b := u.coeff 0; let c := v.coeff 1; let d := v.coeff 0
      have ev (x : ℤ) : (x^2+a*x+b)*(x^2+c*x+d)=x^4-10*x^2+4 := by
        simpa only [shape2 mu u2,shape2 mv v2] using H x
      have h0 := ev 0; have h1 := ev 1; have h2 := ev 2; have hn := ev (-1)
      have h3 := ev (-2)
      have ac : c= -a := by linarith only [h1,hn,h2,h3]
      have bd : b*d=4 := by simpa using h0
      have mid : b+d-a^2= -10 := by rw [ac] at h1 hn; linarith only [h1,hn,bd]
      have odd : a*(d-b)=0 := by rw [ac] at h1 hn; linarith only [h1,hn]
      have no : ∀ A B D : ZMod 8, B*D=4 → B+D-A^2= -10 → A*(D-B)≠0 := by decide +kernel
      exact no a b d (by exact_mod_cast congrArg (Int.castRingHom (ZMod 8)) bd)
        (by simpa using congrArg (Int.castRingHom (ZMod 8)) mid)
        (by simpa using congrArg (Int.castRingHom (ZMod 8)) odd)
  simpa [f] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hirr

/-- **A quartic with split cubic resolvent and Klein four Galois group.**
For $f=X^4-10X^2+4$ and any complex root $\alpha$, the simple field $\mathbb Q(\alpha)$
splits $f$, which is irreducible over $\mathbb Q$. Its Galois group is a Klein four group.
Its pair-product resolvent is $X^3+10X^2-16X-160=(X+10)(X+4)(X-4)$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10, Example 4.12, p. 51, with the resolvent convention of Lemma 4.9, p. 50. The root coordinates and mod-eight irreducibility check are derived here. -/
public theorem klein_quartic_ten_four_splitting {α : ℂ} (hα : α ^ 4 - 10 * α ^ 2 + 4 = 0) :
    let f : ℚ[X] := X ^ 4 - 10 * X ^ 2 + 4
    let K := ℚ⟮α⟯
    Irreducible f ∧ f.IsSplittingField ℚ K ∧ IsKleinFour (K ≃ₐ[ℚ] K) ∧
      (X^3+10*X^2-16*X-160 : ℚ[X]) = (X+10)*(X+4)*(X-4) := by
  classical
  intro f K
  let x : K := AdjoinSimple.gen ℚ α
  have h : x^4-10*x^2+4=0 := Subtype.ext hα
  have nx : x≠0 := by rintro e; rw [e] at h; norm_num at h
  let y := 2/x
  have sum : x^2+y^2=10 := by dsimp [y]; field_simp; linear_combination h
  have prod : x^2*y^2=4 := by dsimp [y]; field_simp; norm_num
  have fact : f.map (algebraMap ℚ K) = (X-C x)*(X-C (-x))*(X-C y)*(X-C (-y)) := by
    simp only [f,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      map_X,Polynomial.map_ofNat,map_neg]
    have hs := congrArg (C : K →+* K[X]) sum; have hp := congrArg (C : K →+* K[X]) prod
    simp only [map_add,map_mul,map_pow,map_ofNat] at hs hp; linear_combination X^2*hs-hp
  have hm : f.Monic := by dsimp [f]; monicity!
  have ha : aeval α f=0 := by simpa [f,map_ofNat] using hα
  have hi : IsIntegral ℚ α := ⟨f,hm,ha⟩
  let pb : PowerBasis ℚ K := adjoin.powerBasis hi
  let := pb.finite
  have sf : f.IsSplittingField ℚ K := by
    refine ⟨?_,?_⟩
    · rw [fact]; exact (((Splits.X_sub_C x).mul (.X_sub_C _)).mul (.X_sub_C _)).mul (.X_sub_C _)
    rw [eq_top_iff,←pb.adjoin_gen_eq_top]; apply Algebra.adjoin_mono
    apply Set.singleton_subset_iff.mpr; apply (hm.mem_rootSet).mpr
    change aeval x f=0; simpa [f,map_ofNat] using h
  let := sf
  let _ : IsGalois ℚ K := IsGalois.of_separable_splitting_field (p := f) irrKlein.separable
  have card : Nat.card (K ≃ₐ[ℚ] K)=4 := by
    rw [IsGalois.card_aut_eq_finrank,adjoin.finrank hi,
      ←minpoly.eq_of_irreducible_of_monic irrKlein ha hm]
    compute_degree!
  have sq (σ : K ≃ₐ[ℚ] K) : σ^2=1 := by
    apply AlgEquiv.coe_toAlgHom_injective; apply pb.algHom_ext
    change σ (σ x)=x
    have e := congrArg σ h
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at e
    have ev := congrArg (eval (σ x)) fact
    have cases : ((σ x=x ∨ σ x= -x) ∨ σ x=y) ∨ σ x= -y := by
      simpa [f,e,sub_eq_zero,add_eq_zero_iff_eq_neg] using ev
    rcases cases with ((a|a)|a)|a
    · rw [a,a]
    · rw [a,map_neg,a,neg_neg]
    · rw [a,show σ y=2/(σ x) by simp [y,map_ofNat],a]; dsimp [y]; field_simp
    · rw [a,map_neg,show σ y=2/(σ x) by simp [y,map_ofNat],a]; dsimp [y]; field_simp
  have dv := Monoid.exponent_dvd_of_forall_pow_eq_one sq
  have ne : Monoid.exponent (K ≃ₐ[ℚ] K) ≠ 1 := by
    intro he; have ss : Subsingleton (K ≃ₐ[ℚ] K) := ⟨fun a b => by
      have A := Monoid.pow_exponent_eq_one a; have B := Monoid.pow_exponent_eq_one b
      rw [he,pow_one] at A B; exact A.trans B.symm⟩
    have one : Nat.card (K ≃ₐ[ℚ] K)=1 := Nat.card_of_subsingleton 1
    omega
  exact ⟨irrKlein,sf,⟨card,((Nat.dvd_prime Nat.prime_two).mp dv).resolve_left ne⟩,by ring⟩

end IntermediateField
