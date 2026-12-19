/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem rationalOrphanTie (a b : ℕ) (pa : 0 < a) (ab : a < b) (cp : a.Coprime b)
    (k l : ℕ) (lt : k < l) :
    (k:ℝ)*((a:ℝ)/b)^k=(l:ℝ)*((a:ℝ)/b)^l ↔ k=a ∧ l=b ∧ b=a+1 := by
  have pb := pa.trans ab; have pr : 0<(a:ℝ)/b := by positivity
  constructor
  · intro eq; let d := l-k; have pd : 0<d := Nat.sub_pos_of_lt lt
    have plus : l=k+d := by dsimp only [d]; omega
    rw [plus,pow_add] at eq
    have realEq : (k:ℝ)=((k+d:ℕ):ℝ)*((a:ℝ)/b)^d := by
      apply mul_right_cancel₀ (pow_pos pr k).ne'; linear_combination eq
    rw [div_pow] at realEq; have nz : (b:ℝ)^d≠0 := by positivity
    have realInt : (k:ℝ)*(b:ℝ)^d=((k+d:ℕ):ℝ)*(a:ℝ)^d := by
      rw [realEq]; field_simp [nz]
    have natEq : k*b^d=(k+d)*a^d := by exact_mod_cast realInt
    have diff : k*(b^d-a^d)=d*a^d := by rw [Nat.mul_sub_left_distrib,natEq,Nat.add_mul]; omega
    have cop : (b^d-a^d).Coprime (a^d) := (Nat.coprime_sub_self_left
      (Nat.pow_le_pow_left ab.le d)).mpr (cp.symm.pow d d)
    have dvd : b^d-a^d ∣ d := cop.dvd_of_dvd_mul_right (diff ▸ dvd_mul_left _ _)
    have small := Nat.le_of_dvd pd dvd
    have lower i : a^i+i≤b^i := by
      induction i with
      | zero => simp
      | succ j ih =>
        have e := Nat.mul_le_mul ih (show a+1≤b by omega)
        have one : 1≤a^j := Nat.one_le_pow _ _ pa
        rw [pow_succ,pow_succ]; nlinarith only [e,one]
    have d1 : d=1 := by
      by_contra h; obtain ⟨j,v⟩ : ∃ j,d=j+2 := ⟨d-2,by omega⟩; rw [v] at small
      have m := Nat.mul_le_mul (lower (j+1)) (show a+1≤b by omega)
      have pow : 1≤a^(j+1) := Nat.one_le_pow _ _ pa
      have gt : a^(j+2)+(j+2)<b^(j+2) := by
        rw [show a^(j+2)=a^(j+1)*a by ring,show b^(j+2)=b^(j+1)*b by ring]
        have more : 1≤(j+1)*a :=
          Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.succ_ne_zero _) pa.ne')
        nlinarith only [m,pow,more]
      omega
    rw [d1,pow_one,pow_one] at small diff; have be : b=a+1 := by omega
    have ka : k=a := by rw [be] at diff; simpa using diff
    exact ⟨ka,by omega,be⟩
  · rintro ⟨ka,lb,ba⟩; rw [ka,lb,ba,pow_succ]; push_cast
    field_simp [show (a:ℝ)+1≠0 by positivity]

/-- **Rational thinning confines indistinguishable lot sizes to a single adjacent pair.**
Each ticket survives independently; an orphan is the sole survivor in its lot. The known miss
probability is $a/b$ in lowest terms, with positive integers $a<b$. Two different positive
lot sizes have the same orphan probability exactly when $b=a+1$ and the sizes are $a,b$.
Consequently, after matching the per-lot orphan probabilities for any two finite inventories
of equal lot count, equal total ticket counts force identical size histograms. Labels need
not match. The response below is the orphan chance times the known common factor $a/(b-a)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up independent finite coordinates. The
rational orphan-rate resonance and inventory consequence are derived here. -/
theorem rational_orphan_lot_inventory (a b : ℕ) (pa : 0 < a) (ab : a < b) (cp : a.Coprime b) :
    let R := fun k : ℕ => (k:ℝ)*((a:ℝ)/b)^k
    (∀ k l : ℕ,0<k → k<l → (R k=R l ↔ k=a ∧ l=b ∧ b=a+1)) ∧
      ∀ (n : ℕ) (x y : Fin n → ℕ), (∀ i,0<x i ∧ 0<y i) → (∀ i,R (x i)=R (y i)) →
        (∑ i,x i)=(∑ i,y i) → ∀ k : ℕ,(univ.filter (fun i => x i=k)).card=
          (univ.filter (fun i => y i=k)).card := by
  intro R; refine ⟨fun k l _ h => rationalOrphanTie a b pa ab cp k l h,?_⟩
  intro n x y _ matchR total k
  let f := fun z : ℕ => if z=k then (1:ℝ) else 0
  let m := (f b-f a)/((b:ℝ)-a); let g := fun z : ℕ => f z-m*z
  have nz : (b:ℝ)-(a:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast ab.ne')
  have tie : g a=g b := by
    dsimp only [g]; have e : m*((b:ℝ)-a)=f b-f a := div_mul_cancel₀ _ nz
    linarith only [show m*(b:ℝ)-m*a=f b-f a by linear_combination e]
  have same i : g (x i)=g (y i) := by
    rcases lt_trichotomy (x i) (y i) with l|e|l
    · obtain ⟨u,v,_⟩ := (rationalOrphanTie _ _ pa ab cp _ _ l).mp (matchR i); rwa [u,v]
    · rw [e]
    · obtain ⟨u,v,_⟩ := (rationalOrphanTie _ _ pa ab cp _ _ l).mp (matchR i).symm
      rw [u,v]; exact tie.symm
  have h := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ => same i
  dsimp only [g] at h; simp only [sum_sub_distrib,←mul_sum] at h
  have t : (∑ i,(x i:ℝ))=∑ i,(y i:ℝ) := by exact_mod_cast total
  rw [t] at h; have result : (∑ i,f (x i))=∑ i,f (y i) := by linarith only [h]
  dsimp only [f] at result; simp only [sum_boole] at result; exact_mod_cast result

end MathlibExt.Probability
