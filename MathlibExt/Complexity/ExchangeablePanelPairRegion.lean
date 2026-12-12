/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypergeometric
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset ProbabilityTheory
open scoped BigOperators

/-- **Two-bit head probabilities have a sharp finite exchangeability region.**
Write an exchangeable binary panel of size $N\ge2$ as a mixture of uniform count layers.
Let $a+s$ be its mean count with integer $0\le a<N$ and $0\le s\le1$. The expected number
of ordered distinct head pairs ranges from $a(a-1)+2as$ to $(N-1)(a+s)$. Divide by
$N(N-1)$ for the double-head probability on two designated distinct bits; the single-bit
mean is $(a+s)/N$. Every intermediate value is attainable. The lower endpoint requires
and suffices for support on $a,a+1$; the upper endpoint requires and suffices for support
on $0,N$. These statements include integral means and deterministic endpoint panels.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a–b), pp. 239–240, discusses uniform count layers and
coordinate restrictions. The sharp two-bit extension region at finite panel size is proved here. -/
theorem exchangeable_panel_pair_region {N a : ℕ} (size : 2 ≤ N) (ha : a < N)
    (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
    let m := (a:ℝ)+s; let L := (a:ℝ)*(a-1:ℝ)+2*a*s; let U := ((N:ℝ)-1)*m
    let mass := fun (p : Fin (N+1) → ℝ) => (∀ j,0≤p j) ∧ (∑ j,p j)=1 ∧ (∑ j,p j*j.val)=m
    let q := fun (p : Fin (N+1) → ℝ) => ∑ j,p j*j.val*(j.val-1:ℝ)
    (∀ p,mass p → (q p=L ↔ ∀ j,p j≠0 → j.val=a ∨ j.val=a+1) ∧
      (q p=U ↔ ∀ j,p j≠0 → j.val=0 ∨ j.val=N)) ∧ ∀ y : ℝ,
      (∃ p,mass p ∧ (∑ j,p j*hypergeometricReal N j.val 2 2)=y) ↔
        y∈Set.Icc (L/((N:ℝ)*(N-1))) (U/((N:ℝ)*(N-1))) := by
  classical
  intro m L U mass q
  let A := fun (j : Fin (N+1)) => ((j.val:ℝ)-a)*((j.val:ℝ)-a-1)
  let B := fun (j : Fin (N+1)) => (j.val:ℝ)*(N-j.val:ℝ)
  have nA j : 0≤A j := by
    dsimp only [A]; by_cases e : j.val≤a
    · have z : (j.val:ℝ)≤a := by exact_mod_cast e
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr z) (by linarith)
    · have h : (a:ℝ)+1≤j.val := by exact_mod_cast (show a+1≤j.val by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have nB j : 0≤B j := mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt))
  have calcA p (hp : mass p) : (∑ j,p j*A j)=q p-L := by
    have t j : p j*A j=p j*j.val*(j.val-1:ℝ)-2*a*(p j*j.val)+((a:ℝ)^2+a)*p j := by
      dsimp only [A]; ring
    simp_rw [t,sum_add_distrib,sum_sub_distrib,←mul_sum,hp.2.1,hp.2.2]; dsimp only [q,L,m]; ring
  have calcB p (hp : mass p) : (∑ j,p j*B j)=U-q p := by
    have t j : p j*B j=((N:ℝ)-1)*(p j*j.val)-p j*j.val*(j.val-1:ℝ) := by dsimp only [B]; ring
    simp_rw [t,sum_sub_distrib,←mul_sum,hp.2.2]; rfl
  have iff0 (p C : Fin (N+1) → ℝ) (hp : mass p) (pos : ∀ j,0≤C j) :
      (∑ j,p j*C j)=0 ↔ ∀ j,p j≠0 → C j=0 := by
    rw [sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp.1 j) (pos j))]
    simp [mul_eq_zero,or_iff_not_imp_left]
  have crit p (hp : mass p) : (q p=L ↔ ∀ j,p j≠0 → j.val=a ∨ j.val=a+1) ∧
      (q p=U ↔ ∀ j,p j≠0 → j.val=0 ∨ j.val=N) := by
    constructor
    · rw [←sub_eq_zero,←calcA p hp,iff0 p A hp nA]
      apply forall_congr'; intro j; apply imp_congr_right; intro _
      dsimp only [A]; rw [mul_eq_zero]; constructor
      · rintro (h|h)
        · exact Or.inl (by exact_mod_cast sub_eq_zero.mp h)
        · right; exact_mod_cast (show (j.val:ℝ)=(a:ℝ)+1 by linarith)
      · rintro (e|e) <;> simp [e]
    · rw [eq_comm,←sub_eq_zero,←calcB p hp,iff0 p B hp nB]
      apply forall_congr'; intro j; apply imp_congr_right; intro _
      dsimp only [B]; simp [mul_eq_zero,sub_eq_zero,eq_comm]
  let atom := fun (i j : Fin (N+1)) => if j=i then (1:ℝ) else 0
  have point i (f : Fin (N+1) → ℝ) : (∑ j,atom i j*f j)=f i := by simp [atom,ite_mul]
  let blend := fun (x : ℝ) (p q : Fin (N+1) → ℝ) j => (1-x)*p j+x*q j
  have mix x p q (f : Fin (N+1) → ℝ) : (∑ j,blend x p q j*f j)=
      (1-x)*(∑ j,p j*f j)+x*(∑ j,q j*f j) := by
    simp [blend,add_mul,mul_assoc,mul_sum,sum_add_distrib]
  have positive x (hx : x∈Set.Icc (0:ℝ) 1) p q (np : ∀ j,0≤p j)
      (nq : ∀ j,0≤q j) j : 0≤blend x p q j :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (np j)) (mul_nonneg hx.1 (nq j))
  let pair := fun x i j => blend x (atom i) (atom j)
  have pairLaw x (hx : x∈Set.Icc (0:ℝ) 1) (i j : Fin (N+1))
      (mean : (1-x)*i.val+x*j.val=m) : mass (pair x i j) := by
    refine ⟨positive x hx _ _ (fun z => by dsimp only [atom]; split <;> norm_num)
      (fun z => by dsimp only [atom]; split <;> norm_num),?_,?_⟩
    · have e := mix x (atom i) (atom j) (fun _ => 1); simp only [mul_one] at e
      simp only [atom,sum_ite_eq',mem_univ,ite_true] at e
      exact e.trans (by ring)
    · rw [show pair x i j=blend x (atom i) (atom j) by rfl,mix,point,point]; exact mean
  have supp x i j z (ne : pair x i j z≠0) : z=i ∨ z=j := by
    by_cases e : z=i
    · exact Or.inl e
    · by_cases f : z=j
      · exact Or.inr f
      · simp [pair,blend,atom,e,f] at ne
  let i : Fin (N+1) := ⟨a,by omega⟩; let j : Fin (N+1) := ⟨a+1,by omega⟩
  let p := pair s i j; have pm : mass p := pairLaw _ hs i j (by dsimp [i,j,m]; push_cast; ring)
  have pl := (crit p pm).1.mpr (fun z ne => (supp _ _ _ z ne).imp
    (fun h => congrArg Fin.val h) (fun h => congrArg Fin.val h))
  have pn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have step : (a:ℝ)+1≤N := by exact_mod_cast ha
  have nn : m/N∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hs.1) pn.le,
    (div_le_one pn).mpr (by dsimp only [m]; linarith only [step,hs.2])⟩
  let u := pair (m/N) 0 (Fin.last N); have um : mass u := pairLaw _ nn _ _ (by simp; field_simp)
  have uu := (crit u um).2.mpr (fun z ne => (supp _ _ _ z ne).imp
    (fun h => congrArg Fin.val h) (fun h => congrArg Fin.val h))
  have n1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have den : 0<(N:ℝ)*(N-1) := mul_pos pn (sub_pos.mpr n1)
  have sample p : (∑ j : Fin (N+1),p j*hypergeometricReal N j.val 2 2)=q p/((N:ℝ)*(N-1)) := by
    dsimp only [q]; rw [sum_div]; apply sum_congr rfl; intro j _
    rw [hypergeometricReal_of_le (by decide : 2≤2)]
    simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.cast_choose_two]
    field_simp [den.ne',pn.ne',(sub_pos.mpr n1).ne']
  refine ⟨crit,?_⟩; intro y; constructor
  · rintro ⟨w,hw,rfl⟩; rw [sample w]
    have l := sum_nonneg (s := univ) (fun j _ => mul_nonneg (hw.1 j) (nA j))
    rw [calcA w hw] at l
    have u := sum_nonneg (s := univ) (fun j _ => mul_nonneg (hw.1 j) (nB j)); rw [calcB w hw] at u
    exact ⟨div_le_div_of_nonneg_right (by linarith) den.le,
      div_le_div_of_nonneg_right (by linarith) den.le⟩
  · rintro ⟨lo,hi⟩
    let z := y*((N:ℝ)*(N-1)); have l : L≤z := (div_le_iff₀ den).mp lo
    have h : z≤U := (le_div_iff₀ den).mp hi
    suffices H : ∃ w,mass w ∧ q w=z by
      obtain ⟨w,hw,e⟩ := H; exact ⟨w,hw,(sample w).trans ((div_eq_iff den.ne').mpr e)⟩
    rcases lt_or_eq_of_le (l.trans h) with lt|eq
    · let t := (z-L)/(U-L)
      have ht : t∈Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr lt.le),
          (div_le_one (sub_pos.mpr lt)).mpr (by linarith)⟩
      refine ⟨blend t p u,⟨positive t ht _ _ pm.1 um.1,?_,?_⟩,?_⟩
      · have e := mix t p u (fun _ => 1); simp only [mul_one,pm.2.1,um.2.1] at e
        exact e.trans (by ring)
      · rw [mix,pm.2.2,um.2.2]; ring
      · have e := mix t p u (fun j => (j.val:ℝ)*(j.val-1:ℝ))
        simp only [←mul_assoc] at e; change q _=(1-t)*q p+t*q u at e
        rw [e,pl,uu]; dsimp only [t]; field_simp [(sub_pos.mpr lt).ne']; ring
    · exact ⟨p,pm,pl.trans (le_antisymm l (h.trans_eq eq.symm))⟩

end MathlibExt.Probability
