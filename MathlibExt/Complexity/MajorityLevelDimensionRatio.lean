/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube

private theorem chooseReal {n k : ℕ} (h : k ≤ n) : (n.choose k:ℝ)=
    n.factorial/(k.factorial*(n-k).factorial:ℝ) := by
  apply (eq_div_iff (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne').mpr
  rw [←mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

/-- **Every higher odd majority level loses an explicit fraction as the dimension rises.**
Set $n=2m+1$ and $k=2j+1$, with $1\le j\le m$. Use the binomial closed form for majority’s
level weight: level multiplicity times the squared common coefficient. Passing from
$n$ to $n+2$ multiplies that positive weight by $1-k/((n+1)(n+2-k))$. In particular
the weight is strictly decreasing at each fixed odd level above one. The two denominator factors
are positive, including at the top level $k=n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollary 5.21, p. 123, states strict decrease with odd input dimension
at fixed odd level. The binomial formula on p. 124 is used for the level weight; the exact
successive ratio is proved here. -/
theorem majority_level_dimension_ratio (m l : ℕ) (hml : l + 1 ≤ m) :
    let j := l+1
    let B := fun t : ℕ => (t.centralBinom:ℝ)/4^t
    let W := fun m => ((2*m+1).choose (2*j+1):ℝ) *
      (B m*(m.choose j:ℝ)/((2*m).choose (2*j):ℝ))^2
    let n := (2*m+1:ℕ); let k := (2*j+1:ℕ)
    0<W m ∧ W (m+1)=W m*(1-(k:ℝ)/(((n:ℝ)+1)*((n:ℝ)+2-k))) ∧ W (m+1)<W m := by
  intro j B W n k
  have hj : j≤m := hml
  have cb u : B u=(2*u).factorial/((u.factorial:ℝ)^2*4^u) := by
    dsimp only [B,Nat.centralBinom]
    rw [chooseReal (show u≤2*u by omega),show 2*u-u=u by omega]; ring
  have form t (ht : j≤t) : W t=(2*(t:ℝ)+1)/(2*j+1)*B t*B j*B (t-j) := by
    dsimp only [W]; rw [chooseReal (show 2*j+1≤2*t+1 by omega),chooseReal ht,
      chooseReal (show 2*j≤2*t by omega),cb,cb,cb]
    have s : 2*t+1-(2*j+1)=2*(t-j) := by omega
    have s' : 2*t-2*j=2*(t-j) := by omega
    rw [s,s',Nat.factorial_succ,Nat.factorial_succ]
    have pw : (4:ℝ)^t=4^j*4^(t-j) := by rw [←pow_add,Nat.add_sub_of_le ht]
    push_cast; rw [pw]; field_simp
  have recB t : B (t+1)=B t*((2*(t:ℝ)+1)/(2*(t+1))) := by
    have h : ((t:ℝ)+1)*((t+1).centralBinom:ℝ)=2*(2*(t:ℝ)+1)*t.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ t
    dsimp only [B]; rw [pow_succ]; field_simp; linear_combination 2*h
  have id : W (m+1)=W m*(1-(k:ℝ)/(((n:ℝ)+1)*((n:ℝ)+2-k))) := by
    rw [form _ (by omega),form m hj,show m+1-j=(m-j)+1 by omega,recB m,recB (m-j)]
    dsimp only [k,n]; push_cast [Nat.cast_sub hj]; have jm : (j:ℝ)≤m := by exact_mod_cast hj
    have a : (2*(m:ℝ)+1)+2-(2*j+1)≠0 := by linarith
    have b : (m:ℝ)-j+1≠0 := by linarith
    field_simp; ring
  have pw : 0<W m := by
    dsimp only [W,B]; have c := Nat.choose_pos (show 2*j+1≤2*m+1 by omega)
    have e := Nat.choose_pos hj; have f := Nat.choose_pos (show 2*j≤2*m by omega)
    have a := Nat.centralBinom_pos m
    exact mul_pos (by exact_mod_cast c) (sq_pos_of_pos (div_pos (mul_pos (div_pos
      (by exact_mod_cast a) (by positivity)) (by exact_mod_cast e)) (by exact_mod_cast f)))
  refine ⟨pw,id,?_⟩; rw [id]; apply mul_lt_of_lt_one_right pw
  have pos : 0<(n:ℝ)+2-k := by
    dsimp only [n,k]; push_cast; have := (show (j:ℝ)≤m by exact_mod_cast hj); linarith
  have pk : 0<(k:ℝ) := by dsimp [k]; positivity
  linarith only [div_pos pk (mul_pos (by positivity : 0<(n:ℝ)+1) pos)]

end BooleanCube
