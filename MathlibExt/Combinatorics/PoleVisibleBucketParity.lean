/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Parity sweeps of a hash bucket

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes static bucket collisions. The independent
resident arrivals, parity detector and full odds-multiplicity inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PoleVisibleBucketParity
open Polynomial Finset

/-- **Affine parity readout when resident activation odds scale with exposure.** A
resident with positive inverse odds $a$ joins independently with probability $t/(a+t)$
at nonnegative exposure $t$. The difference between the even and odd probabilities
is the product of the individual sign means. The device adds a floor after scaling
that difference by a fixed nonzero gain. Equal inverse odds are retained with multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers hash buckets for static addresses. The
exposure-dependent resident selection and parity readout are defined here. -/
noncomputable def scan (M : Multiset ℝ) (f g t : ℝ) :=
  f+g*(M.map (fun a ↦ t-a)).prod/(M.map (fun a ↦ -t-a)).prod

/-- **A finite exposure sweep identifies all inverse odds, even with unknown gain and floor.**
Compare two nonempty finite resident populations with positive inverse odds and nonzero
gains. More distinct nonnegative exposures than the *sum* of their sizes suffice.
Equal parity readings force equality as multisets, including population size and
all repeated parameters, and equality of the two device parameters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses bucket collisions. The finite-sweep
identification of the full parity response behind an unknown affine device is derived here. -/
theorem identify (M N : Multiset ℝ) (f g F G : ℝ) (S : Finset ℝ) (key : ∀ x ∈ S, 0 ≤ x)
    (pm : ∀ a ∈ M, 0 < a) (pn : ∀ a ∈ N, 0 < a) (live : ∃ a, a ∈ M) (gain : g ≠ 0 ∧ G ≠ 0)
    (many : M.card + N.card < S.card) :
    (∀ x∈S,scan M f g x=scan N F G x) ↔ M=N ∧ f=F ∧ g=G := by
  classical
  let D := fun (s : Multiset ℝ) ↦ (s.map (fun a ↦ X-C a)).prod
  let U := fun (s : Multiset ℝ) ↦ (s.map (fun a ↦ -(X-C (-a)))).prod
  have ed s x : (D s).eval (-x)=(s.map (fun a ↦ -x-a)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp [D]
    | cons a s ih => simpa [D,eval_mul] using congrArg ((-x-a)*·) ih
  have eu s x : (U s).eval (-x)=(s.map (fun a ↦ x-a)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp [U]
    | cons a s ih =>
      simp only [U,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_neg,eval_sub,eval_X,eval_C]
      change -(-x- -a)*(U s).eval (-x)=_; rw [ih]; ring
  have nz s (pos : ∀ a∈s,0<a) x (hx : 0≤x) : (D s).eval (-x)≠0 := by
    rw [ed]; apply Multiset.prod_ne_zero; intro h; obtain ⟨a,ha,v⟩ := Multiset.mem_map.mp h
    linarith only [hx,pos a ha,v]
  let P := fun s f g ↦ C f*D s+C g*U s
  have degree s f g : (P s f g).natDegree≤s.card := by
    have degU : (U s).natDegree≤s.card := by
      induction s using Multiset.induction_on with
      | empty => simp [U]
      | cons a s ih =>
        simp only [U,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
        apply (natDegree_mul_le ..).trans; rw [natDegree_neg,natDegree_X_sub_C]
        change 1+(U s).natDegree≤s.card+1; omega
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (natDegree_multiset_prod_X_sub_C_eq_card s).le) ((natDegree_C_mul_le ..).trans degU))
  have eqAt s f g x : scan s f g x=f+g*(U s).eval (-x)/(D s).eval (-x) := by rw [ed,eu]; rfl
  have cop (s t : Multiset ℝ) (ps : ∀ a∈s,0<a) (pt : ∀ a∈t,0<a) : IsCoprime (D s) (U t) := by
    induction s using Multiset.induction_on with
    | empty => simpa [D] using (isCoprime_one_left : IsCoprime (1:ℝ[X]) (U t))
    | cons a s ih =>
      have pa : 0<a := ps a (by simp); simp only [D,Multiset.map_cons,Multiset.prod_cons]
      apply IsCoprime.mul_left _ (ih (fun b hb ↦ ps b (by simp [hb])))
      clear ih; induction t using Multiset.induction_on with
      | empty => simpa [U] using (isCoprime_one_right : IsCoprime (X-C a) (1:ℝ[X]))
      | cons b t it =>
        have pb : 0<b := pt b (by simp); simp only [U,Multiset.map_cons,Multiset.prod_cons]
        have sep := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by linarith : a- -b≠0))
        exact sep.neg_right.mul_right (it (fun c hc ↦ pt c (by simp [hc])))
  have monic s : (D s).Monic := by
    induction s using Multiset.induction_on with
    | empty => simp [D]
    | cons a s ih =>
      simpa only [D,Multiset.map_cons,Multiset.prod_cons] using (monic_X_sub_C a).mul ih
  have divides s t f g F G (ps : ∀ a∈s,0<a) (ng : g≠0)
      (e : P s f g*D t=P t F G*D s) : D s ∣ D t := by
    apply (cop s s ps ps).dvd_of_dvd_mul_left
    refine ⟨C g⁻¹*(P t F G-C f*D t),?_⟩
    have h : C g⁻¹*C g=(1:ℝ[X]) := by rw [←C_mul,inv_mul_cancel₀ ng,C_1]
    dsimp only [P] at e ⊢; linear_combination C g⁻¹*e-(U s*D t)*h
  constructor
  · intro obs
    have e : P M f g*D N=P N F G*D M := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ -(i:ℝ))
        (fun i j z ↦ Subtype.ext (neg_injective z))
      · intro i; have z := obs i i.2; rw [eqAt,eqAt] at z
        have m := nz M pm i (key _ i.2); have n := nz N pn i (key _ i.2)
        simp only [P,eval_mul,eval_add,eval_C]; field_simp at z; linear_combination z
      · rw [Fintype.card_coe]; apply lt_of_le_of_lt _ many; apply max_le
        all_goals
          apply (natDegree_mul_le ..).trans
          rw [show ∀ s,(D s).natDegree=s.card from natDegree_multiset_prod_X_sub_C_eq_card]
          linarith [degree M f g,degree N F G]
    have den := eq_of_monic_of_associated (monic M) (monic N) (associated_of_dvd_dvd
      (divides _ _ _ _ _ _ pm gain.1 e) (divides _ _ _ _ _ _ pn gain.2 e.symm))
    have eq := congrArg roots den
    have dr : ∀ s,(D s).roots=s := roots_multiset_prod_X_sub_C
    rw [dr,dr] at eq
    subst N; have peq := mul_right_cancel₀ (monic M).ne_zero e
    obtain ⟨a,ha⟩ := live; have pos := pm a ha
    have vanish : (U M).eval (-a)=0 := by
      rw [eu]; exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a,ha,sub_self _⟩)
    have offset := congrArg (eval (-a)) peq
    simp only [P,eval_add,eval_mul,eval_C,vanish,mul_zero,add_zero] at offset
    have floor := mul_right_cancel₀ (nz M pm a pos.le) offset
    subst F; have at0 := congrArg (eval 0) peq; simp only [P,eval_add,eval_mul,eval_C] at at0
    have n0 : (U M).eval 0≠0 := by
      have h := nz M pm 0 le_rfl; rw [ed] at h
      have r := eu M 0; simp only [neg_zero] at h r; rw [r]; exact h
    exact ⟨rfl,rfl,mul_right_cancel₀ n0 (add_left_cancel at0)⟩
  · rintro ⟨rfl,rfl,rfl⟩ _ _; rfl

end MathlibExt.Combinatorics.PoleVisibleBucketParity
