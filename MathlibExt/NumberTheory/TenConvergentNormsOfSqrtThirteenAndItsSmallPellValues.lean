/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The ten convergent norms of the square root of thirteen -/

namespace MetaMathlibExt
open GenContFract
private noncomputable abbrev r := Real.sqrt 13
private def M : Fin 5 → ℤ := ![3,1,2,1,3]
private def Q : Fin 5 → ℤ := ![4,3,3,4,1]
private def a : Fin 5 → ℤ := ![1,1,1,1,6]
private lemma cert (i : Fin 5) : 0<Q i ∧ M (i+1)≤3 ∧
    a i * Q i = M i + M (i+1) ∧ M (i+1)^2+Q i*Q (i+1)=13 ∧
    3+1+M i≤(a i+1)*Q i := by revert i; decide +kernel
private lemma bounds : 3<r ∧ r<4 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤13); have h' := Real.sqrt_nonneg (13:ℝ)
  dsimp [r]; constructor <;> nlinarith
private noncomputable def state (i : Fin 5) : IntFractPair ℝ :=
  ⟨a i,(r-M (i+1))/Q i⟩
private lemma make (i : Fin 5) : IntFractPair.of ((r+M i)/Q i)=state i := by
  obtain ⟨qp,mp,add,_,hi⟩ := cert i
  have pos : 0<(Q i:ℝ) := by exact_mod_cast qp
  have m : (M (i+1):ℝ)≤3 := by exact_mod_cast mp
  have A : (a i:ℝ)*Q i=M i+M (i+1) := by exact_mod_cast add
  have B : (4:ℝ)+M i≤(a i+1:ℝ)*Q i := by exact_mod_cast hi
  have fl : ⌊(r+M i)/Q i⌋=a i := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ pos).mpr (by linarith [bounds.1]),
    (div_lt_iff₀ pos).mpr (by linarith [bounds.2])⟩
  simp only [IntFractPair.of,Int.fract,fl,state,IntFractPair.mk.injEq,true_and]
  field_simp; linear_combination -A
private lemma posFr (i : Fin 5) : 0<(state i).fr := by
  have h : (M (i+1):ℝ)≤3 := by exact_mod_cast (cert i).2.1
  apply div_pos
  · linarith [bounds.1]
  · exact_mod_cast (cert i).1
private lemma move (i : Fin 5) : IntFractPair.of (state i).fr⁻¹=state (i+1) := by
  rw [← make (i+1)]; congr 1; change ((r-M (i+1))/Q i)⁻¹=_
  have A : (M (i+1):ℝ)^2+(Q i:ℝ)*Q (i+1)=13 := by exact_mod_cast (cert i).2.2.2.1
  have S : r^2=13 := Real.sq_sqrt (by norm_num)
  have h : r-(M (i+1):ℝ)≠0 := by
    have m : (M (i+1):ℝ)≤3 := by exact_mod_cast (cert i).2.1
    linarith [bounds.1]
  have P : (Q (i+1):ℝ)≠0 := by exact_mod_cast (cert (i+1)).1.ne'
  rw [inv_div]; field_simp; nlinarith only [A,S]
private lemma floorR : ⌊r⌋=3 := Int.floor_eq_iff.mpr ⟨bounds.1.le,by norm_num; exact bounds.2⟩
private abbrev ix (n : ℕ) : Fin 5 := ⟨n%5,Nat.mod_lt _ (by decide)⟩
private lemma nextIx (n : ℕ) : ix (n+1)=ix n+1 := by
  apply Fin.ext; change (n+1)%5=(n%5+1)%5; omega
private lemma stream (n : ℕ) : IntFractPair.stream r (n+1)=some (state (ix n)) := by
  induction n with
  | zero =>
    rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero r) (by
      change r-↑⌊r⌋≠0; rw [floorR]; push_cast; linarith [bounds.1])]
    change some (IntFractPair.of (IntFractPair.of r).fr⁻¹)=some (state 0)
    rw [← make (0 : Fin 5)]; congr 2
    change (r-↑⌊r⌋)⁻¹=(r+((M 0:ℤ):ℝ))/Q 0
    rw [floorR,show M 0=3 by decide,show Q 0=4 by decide]; push_cast
    have S : r^2=13 := Real.sq_sqrt (by norm_num)
    have H : r-3≠0 := by linarith [bounds.1]
    field_simp; nlinarith only [S]
  | succ n ih =>
    rw [IntFractPair.stream_succ_of_some ih (posFr (ix n)).ne',move,nextIx]
private lemma digit (n : ℕ) : (GenContFract.of r).s.get? n = some ⟨1, (a (ix n):ℝ)⟩ :=
  get?_of_eq_some_of_succ_get?_intFractPair_stream (stream n)
private def pair : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | 1 => (3,1)
  | n+2 => (a (ix n)*(pair (n+1)).1+(pair n).1,a (ix n)*(pair (n+1)).2+(pair n).2)
private lemma cont (n : ℕ) : (GenContFract.of r).contsAux n=⟨((pair n).1:ℝ),((pair n).2:ℝ)⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => change (⟨1,0⟩ : Pair ℝ)=_; norm_num [pair]
  | one => change (⟨↑⌊r⌋,1⟩ : Pair ℝ)=_; rw [floorR]; norm_num [pair]
  | more n h j => rw [contsAux_recurrence (digit n) h j]; simp [pair]
private def step (z : ℤ × ℤ) := (18*z.1+65*z.2,5*z.1+18*z.2)
private lemma shift (n : ℕ) : pair (n+5)=step (pair n) := by
  induction n using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more n h j =>
    have I : ix (n+5)=ix n := Fin.ext (by change (n+5)%5=n%5; omega)
    change pair (n+5+2)=step (pair (n+2))
    rw [pair,show n+5+1=n+1+5 by omega,j,h,I]; conv_rhs => rw [pair]
    unfold step; simp only; congr 1 <;> ring
private def value (n : ℕ) := (pair (n+1)).1^2-13*(pair (n+1)).2^2
private def table : Fin 10 → ℤ := ![-4,3,-3,4,-1,4,-3,3,-4,1]
private lemma firstTen : ∀ j : Fin 10, value j=table ⟨j.val%10,Nat.mod_lt _ (by decide)⟩ := by
  decide +kernel
private lemma vals (n : ℕ) : value n=table ⟨n%10,by omega⟩ := by
  have sign (k : ℕ) : value (k+5)= -value k := by
    dsimp only [value]; rw [show k+5+1=k+1+5 by omega,shift]; dsimp [step]; ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n<10
    · exact firstTen ⟨n,hn⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 10≤n by omega)
      rw [show 10+k=k+5+5 by omega,sign,sign,neg_neg,ih k (by omega)]
      congr 1; apply Fin.ext; simp; omega

/-- **Convergent norms for the square root of thirteen follow a ten-term cycle.**
Write $\sqrt{13}=[3;b_0,b_1,\dots]$ as a regular continued fraction and let $p_n/q_n$ be
its convergents, indexed from $p_0/q_0=3/1$. Then $b_n$ is the entry of index $n$ modulo $5$
(counting from $0$) of $(1,1,1,1,6)$ for every $n\ge0$, and
$(p_{n+5},q_{n+5})=(18p_n+65q_n,\,5p_n+18q_n)$ for every $n\ge0$. The norms $p_n^2-13q_n^2$
repeat $(-4,3,-3,4,-1,4,-3,3,-4,1)$ in that order, with period $10$. Finally, a nonzero
integer $N$ with $|N|<\sqrt{13}$ equals $x^2-13y^2$ for some integers $x,y$ if and only if
$N\in\{-3,-1,1,3\}$.

Source: K. Conrad, [*Pell’s equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
Example 5.4, p. 11. The five-step matrix certifying every subsequent norm is derived here. -/
public theorem ten_convergent_norms_of_sqrt_thirteen_and_its_small_pell_values :
    let g := GenContFract.of (Real.sqrt 13)
    (∀ n : ℕ, g.s.get? n=some ⟨1, (![1,1,1,1,6] : Fin 5 → ℝ) ⟨n%5,by omega⟩⟩) ∧
    (∀ n : ℕ, g.nums (n+5)=18*g.nums n+65*g.dens n ∧ g.dens (n+5)=5*g.nums n+18*g.dens n) ∧
    (∀ n : ℕ, g.nums n^2-13*g.dens n^2=
      (( ![-4,3,-3,4,-1,4,-3,3,-4,1] : Fin 10 → ℤ) ⟨n%10,by omega⟩ : ℤ)) ∧
    ∀ N : ℤ, N≠0 → |(N:ℝ)|<Real.sqrt 13 →
      ((∃ x y : ℤ, x^2-13*y^2=N) ↔ N= -3 ∨ N= -1 ∨ N=1 ∨ N=3) := by
  have co (n : ℕ) : (GenContFract.of r).nums n=((pair (n+1)).1:ℝ) ∧
      (GenContFract.of r).dens n=((pair (n+1)).2:ℝ) :=
    ⟨congrArg Pair.a (cont (n+1)),congrArg Pair.b (cont (n+1))⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro n; rw [digit]; have eq (i : Fin 5) : (a i:ℝ)=(![1,1,1,1,6] : Fin 5 → ℝ) i := by
      fin_cases i <;> norm_num [a]
    rw [eq]
  · intro n; change (GenContFract.of r).nums _=_ ∧ (GenContFract.of r).dens _=_
    rw [(co (n+5)).1,(co (n+5)).2,(co n).1,(co n).2,show n+5+1=n+1+5 by omega,shift]
    simp [step]
  · intro n; change (GenContFract.of r).nums n^2-13*(GenContFract.of r).dens n^2=_
    rw [(co n).1,(co n).2]; exact_mod_cast vals n
  · intro N ne hi; have nh : |(N:ℝ)|<4 := hi.trans bounds.2
    have nh' : -4<N ∧ N<4 := by exact_mod_cast abs_lt.mp nh
    constructor
    · rintro ⟨x,y,E⟩
      have mod := congrArg (Int.castRingHom (ZMod 13)) E
      simp only [map_sub,map_pow,map_mul,Int.coe_castRingHom] at mod
      have not2 : ∀ z : ZMod 13, z^2≠2 ∧ z^2≠ -2 := by decide +kernel
      by_contra! h; have Z : N=2 ∨ N= -2 := by omega
      rcases Z with rfl|rfl <;> norm_num at mod
        <;> rw [show (13:ZMod 13)=0 by decide,zero_mul,sub_zero] at mod
        <;> specialize not2 (x:ZMod 13) <;> tauto
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨7,2,by decide⟩
      · exact ⟨18,5,by decide⟩
      · exact ⟨649,180,by decide⟩
      · exact ⟨4,1,by decide⟩

end MetaMathlibExt
