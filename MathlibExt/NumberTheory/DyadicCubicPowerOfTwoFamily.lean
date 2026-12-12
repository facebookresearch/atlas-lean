/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-!
# The dyadic splitting threshold for a family of irreducible cubics

## References

* Keith Conrad, *Dedekind's index theorem*, Example 5.9.
-/

open Polynomial
namespace PadicInt
private noncomputable abbrev poly (R : Type*) [CommRing R] (n : ℕ) : R[X] := X^3-X+C ((2:R)^n)

private lemma num (R : Type*) [CommRing R] [Nontrivial R] (k : R) :
    (X^3-X+C k).natDegree=3 := by compute_degree!

private lemma monic (R : Type*) [CommRing R] [Nontrivial R] (k : R) :
    (X^3-X+C k).Monic := by monicity!

private lemma n2Z : ‖(2:ℤ_[2])‖=(1/2:ℝ) := by simpa using (norm_p (p := 2))
private lemma n2Q : ‖(2:ℚ_[2])‖=(1/2:ℝ) := by simpa using (Padic.norm_p (p := 2))

private lemma global (n : ℕ) : Irreducible (poly ℚ n) := by
  let f := poly ℤ n; have mon : f.Monic := by dsimp [f,poly]; monicity!
  have nd : (f.map (Int.castRingHom (ZMod 3))).natDegree=3 := by
    rw [mon.natDegree_map]; dsimp [f,poly]; compute_degree!
  have ir : Irreducible (f.map (Int.castRingHom (ZMod 3))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [nd]; decide); intro c h
    have H : c^3-c+(2:ZMod 3)^n=0 := by simpa [f,poly,IsRoot.def] using h
    rw [(by decide : ∀ i : ZMod 3, i^3=i) c,sub_self,zero_add] at H
    exact pow_ne_zero _ (by decide : (2:ZMod 3)≠0) H
  simpa [f,poly,C_ofNat] using (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (mon.irreducible_of_irreducible_map _ f ir)

open Classical in
private lemma liftRoot (n : ℕ) (hn : 3 ≤ n) (a : ℤ_[2]) (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    ∃! z : ℤ_[2], z^3-z+2^n=0 ∧ ‖z-a‖ < (if a=0 then 1 else 1/2 : ℝ) := by
  classical
  let f := poly ℤ_[2] n
  have dv : ‖aeval a f.derivative‖=(if a=0 then 1 else 1/2 : ℝ) := by
    have D : f.derivative=3*X^2-1 := by
      simp only [f,poly,derivative_add,derivative_sub,derivative_X_pow,
        derivative_X,derivative_C,add_zero]; norm_num [C_ofNat]
    rw [D]; rcases ha with rfl|rfl|rfl <;> norm_num [map_ofNat,n2Z]
  have atA : ‖aeval a f‖=(1/2:ℝ)^n := by
    have e : aeval a f=(2:ℤ_[2])^n := by rcases ha with rfl|rfl|rfl <;> simp [poly,f]; ring
    rw [e,norm_pow,n2Z]
  have low : (1/2:ℝ)^n≤(1/2)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have test : ‖aeval a f‖< ‖aeval a f.derivative‖^2 := by rw [atA,dv]; split <;> linarith
  obtain ⟨z,r,dist,_,uniq⟩ := hensels_lemma test
  refine ⟨z,⟨by simpa [f,poly] using r,by rwa [dv] at dist⟩,?_⟩
  rintro w ⟨u,v⟩; apply uniq w (by simpa [f,poly] using u); rwa [dv]

open Classical in
/-- **The dyadic splitting threshold is three for the cubic with constant term a power of two.**
For $n\ge1$ the cubic $X^3-X+2^n$ is irreducible over the rationals. It splits over $\mathbb Q_2$
exactly when $n\ge3$, and then its three $2$-adic integer roots lie one in each of the balls
$|z|<1$, $|z-1|<1/2$ and $|z+1|<1/2$.

Source: Keith Conrad, [*Dedekind's index theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf), Example 5.9, p. 14. The exclusion at indices one and two and the precise residue balls are derived here. -/
public theorem dyadic_splitting_threshold_cubic_power_of_two_family (n : ℕ) (hn : 1 ≤ n) :
    Irreducible (X^3-X+C ((2:ℚ)^n)) ∧ ((X^3-X+C ((2:ℚ_[2])^n)).Splits ↔ 3≤n) ∧
      (3≤n → ∀ a : ℤ_[2], a=0 ∨ a=1 ∨ a= -1 →
        ∃! z : ℤ_[2], z^3-z+2^n=0 ∧ ‖z-a‖<(if a=0 then 1 else 1/2 : ℝ)) := by
  classical
  let f (R : Type) [CommRing R] := poly R n
  change Irreducible (f ℚ) ∧ ((f ℚ_[2]).Splits ↔ 3≤n) ∧ _
  refine ⟨global n,⟨?_,?_⟩,liftRoot n⟩
  · intro sp; by_contra! lo
    have even (r : ℚ_[2]) (hr : (f ℚ_[2]).IsRoot r) : ‖r‖<1 := by
      have root : r^3=r-2^n := by have h : r^3-r+2^n=0 := by simpa [f,IsRoot.def] using hr
                                  linear_combination h
      have int : ‖r‖≤1 := by
        have h := IsUltrametricDist.norm_add_le_max r (-((2:ℚ_[2])^n))
        rw [←sub_eq_add_neg,←root,norm_neg,norm_pow] at h
        have b : ‖(2:ℚ_[2])^n‖≤1 := by
          rw [norm_pow,n2Q]; exact pow_le_one₀ (by norm_num) (by norm_num)
        by_contra! big; rw [max_eq_left (by linarith)] at h
        nlinarith [mul_pos (sub_pos.mpr big) (show 0<‖r‖^2+‖r‖ by positivity)]
      let w : ℤ_[2] := ⟨r,int⟩; have W : w^3=w-2^n := Subtype.ext root
      have E := congrArg (toZModPow (p := 2) 3) W
      change ‖w‖<1; apply not_isUnit_iff.mp; intro unit
      have D : (toZModPow 3 w)^3=(toZModPow 3 w)-2^n := by simpa [map_ofNat] using E
      obtain ⟨v,hv⟩ := unit.map (toZModPow 3)
      have prod : (toZModPow 3 w)*(v⁻¹: (ZMod 8)ˣ)=1 := by rw [←hv]; simp
      change (toZModPow 3 w)*((v⁻¹).val)=1 at prod
      have cert : ∀ z u : ZMod 8, z*u=1 → z^3≠z-2 ∧ z^3≠z-2^2 := by decide
      interval_cases n <;> first | exact (cert _ _ prod).1 D | exact (cert _ _ prod).2 D
    have nd : (f ℚ_[2]).natDegree=3 := num _ _
    let roots := (f ℚ_[2]).roots
    have eq := sp.eq_prod_roots_of_monic (monic _ _)
    have eval1 := congrArg (eval (1:ℚ_[2])) eq
    rw [eval_multiset_prod] at eval1
    have unit (r : ℚ_[2]) (hr : r∈roots) : ‖1-r‖=1 := by
      have h := even r
        ((mem_roots (ne_zero_of_natDegree_gt (by omega : 0<(f ℚ_[2]).natDegree))).mp hr)
      rw [sub_eq_add_neg,Padic.add_eq_max_of_ne (by rw [norm_one,norm_neg]; exact h.ne'),
        norm_one,norm_neg,max_eq_left h.le]
    have prodnorm (s : Multiset ℚ_[2]) (h : ∀ r∈s, ‖1-r‖=1) : ‖(s.map (fun r => 1-r)).prod‖=1 := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,h r (by simp),one_mul]
        exact ih (fun v hv => h v (by simp [hv]))
    have norms : ‖eval 1 (f ℚ_[2])‖=1 := by
      rw [eval1]; simp only [Multiset.map_map,Function.comp_def,eval_sub,eval_X,eval_C]
      exact prodnorm _ unit
    have lhs : eval 1 (f ℚ_[2])=(2:ℚ_[2])^n := by simp [f]
    rw [lhs,norm_pow,n2Q] at norms
    exact (pow_lt_one₀ (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (by omega : n≠0)).ne norms
  · intro h; obtain ⟨a,⟨ra,da⟩,_⟩ := liftRoot n h 0 (Or.inl rfl)
    obtain ⟨b,⟨rb,db⟩,_⟩ := liftRoot n h 1 (Or.inr (Or.inl rfl))
    obtain ⟨c,⟨rc,dc⟩,_⟩ := liftRoot n h (-1) (Or.inr (Or.inr rfl))
    norm_num at da db dc
    have ne (u v x : ℤ_[2]) (hu : ‖x-u‖<‖u-v‖) (hv : ‖x-v‖<‖u-v‖) : False := by
      have I := IsUltrametricDist.norm_add_le_max (x-v) (-(x-u))
      rw [←sub_eq_add_neg,show (x-v)-(x-u)=u-v by ring,norm_neg] at I; exact (max_lt hv hu).not_ge I
    have ab : a≠b := by
      rintro rfl; exact ne 0 1 a (by simpa using da)
        (by simpa using (show ‖a-1‖<1 by linarith))
    have ac : a≠c := by
      rintro rfl; exact ne 0 (-1) a (by simpa using da)
        (by simpa using (show ‖a+1‖<1 by linarith))
    have bc : b≠c := by rintro rfl; apply ne 1 (-1) b <;> norm_num [n2Z] <;> assumption
    let S : Finset ℤ_[2] := {a,b,c}
    have sz : S.card=3 := by simp [S,ab,ac,bc]
    have rt : (f ℤ_[2]).roots=S.val := roots_eq_of_natDegree_le_card_of_ne_zero (by
      intro u m; simp only [S,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl <;> simpa [f] using ‹_›)
      (by rw [sz,num ℤ_[2] (2^n)]) (monic _ _).ne_zero
    have spl : (f ℤ_[2]).Splits := splits_iff_card_roots.mpr (by
      rw [rt]; change S.card=_; rw [sz,num ℤ_[2] (2^n)])
    simpa [f,poly,C_ofNat] using spl.map (algebraMap ℤ_[2] ℚ_[2])

end PadicInt
