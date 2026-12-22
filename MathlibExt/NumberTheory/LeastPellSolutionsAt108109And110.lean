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
public import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # Least positive Pell points at three consecutive radicands -/

namespace MetaMathlibExt
open GenContFract
private noncomputable abbrev r := Real.sqrt 109
private def M : Fin 15 → ℤ := ![10,8,7,5,9,7,8,10,8,7,9,5,7,8,10]
private def Q : Fin 15 → ℤ := ![9,5,12,7,4,15,3,3,15,4,7,12,5,9,1]
private def a : Fin 15 → ℤ := ![2,3,1,2,4,1,6,6,1,4,2,1,3,2,20]
private lemma cert (i : Fin 15) : 0<Q i ∧ M (i+1)≤10 ∧
    a i * Q i = M i + M (i+1) ∧ M (i+1)^2+Q i*Q (i+1)=109 ∧
    10+1+M i≤(a i+1)*Q i := by revert i; decide +kernel
private lemma bounds : 10<r ∧ r<11 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤109); have h' := Real.sqrt_nonneg (109:ℝ)
  dsimp [r]; constructor <;> nlinarith
private noncomputable def state (i : Fin 15) : IntFractPair ℝ :=
  ⟨a i,(r-M (i+1))/Q i⟩
private lemma make (i : Fin 15) : IntFractPair.of ((r+M i)/Q i)=state i := by
  obtain ⟨qp,mp,add,_,hi⟩ := cert i
  have pos : 0<(Q i:ℝ) := by exact_mod_cast qp
  have m : (M (i+1):ℝ)≤10 := by exact_mod_cast mp
  have A : (a i:ℝ)*Q i=M i+M (i+1) := by exact_mod_cast add
  have B : (11:ℝ)+M i≤(a i+1:ℝ)*Q i := by exact_mod_cast hi
  have fl : ⌊(r+M i)/Q i⌋=a i := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ pos).mpr (by linarith [bounds.1]),
    (div_lt_iff₀ pos).mpr (by linarith [bounds.2])⟩
  simp only [IntFractPair.of,Int.fract,fl,state,IntFractPair.mk.injEq,true_and]
  field_simp; linear_combination -A
private lemma posFr (i : Fin 15) : 0<(state i).fr := by
  have h : (M (i+1):ℝ)≤10 := by exact_mod_cast (cert i).2.1
  apply div_pos
  · linarith [bounds.1]
  · exact_mod_cast (cert i).1
private lemma move (i : Fin 15) : IntFractPair.of (state i).fr⁻¹=state (i+1) := by
  rw [← make (i+1)]; congr 1; change ((r-M (i+1))/Q i)⁻¹=_
  have A : (M (i+1):ℝ)^2+(Q i:ℝ)*Q (i+1)=109 := by exact_mod_cast (cert i).2.2.2.1
  have S : r^2=109 := Real.sq_sqrt (by norm_num)
  have h : r-(M (i+1):ℝ)≠0 := by
    have m : (M (i+1):ℝ)≤10 := by exact_mod_cast (cert i).2.1
    linarith [bounds.1]
  have P : (Q (i+1):ℝ)≠0 := by exact_mod_cast (cert (i+1)).1.ne'
  rw [inv_div]; field_simp; nlinarith only [A,S]
private lemma floorR : ⌊r⌋=10 := Int.floor_eq_iff.mpr ⟨bounds.1.le,by norm_num; exact bounds.2⟩
private abbrev ix (n : ℕ) : Fin 15 := ⟨n%15,Nat.mod_lt _ (by decide)⟩
private lemma nextIx (n : ℕ) : ix (n+1)=ix n+1 := by
  apply Fin.ext; change (n+1)%15=(n%15+1)%15; omega
private lemma stream (n : ℕ) : IntFractPair.stream r (n+1)=some (state (ix n)) := by
  induction n with
  | zero =>
    rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero r) (by
      change r-↑⌊r⌋≠0; rw [floorR]; push_cast; linarith [bounds.1])]
    change some (IntFractPair.of (IntFractPair.of r).fr⁻¹)=some (state 0)
    rw [← make (0 : Fin 15)]; congr 2
    change (r-↑⌊r⌋)⁻¹=(r+((M 0:ℤ):ℝ))/Q 0
    rw [floorR,show M 0=10 by decide,show Q 0=9 by decide]; push_cast
    have S : r^2=109 := Real.sq_sqrt (by norm_num)
    have H : r-10≠0 := by linarith [bounds.1]
    field_simp; nlinarith only [S]
  | succ n ih =>
    rw [IntFractPair.stream_succ_of_some ih (posFr (ix n)).ne',move,nextIx]
private lemma digit (n : ℕ) : (GenContFract.of r).s.get? n = some ⟨1, (a (ix n):ℝ)⟩ :=
  get?_of_eq_some_of_succ_get?_intFractPair_stream (stream n)
private def pair : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | 1 => (10,1)
  | n+2 => (a (ix n)*(pair (n+1)).1+(pair n).1,a (ix n)*(pair (n+1)).2+(pair n).2)
private lemma cont (n : ℕ) : (GenContFract.of r).contsAux n=⟨((pair n).1:ℝ),((pair n).2:ℝ)⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => change (⟨1,0⟩ : Pair ℝ)=_; norm_num [pair]
  | one => change (⟨↑⌊r⌋,1⟩ : Pair ℝ)=_; rw [floorR]; norm_num [pair]
  | more n h j => rw [contsAux_recurrence (digit n) h j]; simp [pair]
private lemma excludeSmall (d b : ℕ) (cert : ∀ j : Fin (b+1), j.val≠0 →
    let S := d*j.val^2+1; S.sqrt^2≠S) (x y : ℤ) (Y : 0<y) (E : x^2-(d:ℤ)*y^2=1) :
    (b:ℤ)<y := by
  by_contra! H; let j : Fin (b+1) := ⟨y.toNat,by omega⟩
  have S : d*j.val^2+1=x.natAbs^2 := by
    change d*y.toNat^2+1=x.natAbs^2; zify; rw [sq_abs,Int.toNat_of_nonneg Y.le]; omega
  have V := cert j (by change y.toNat≠0; omega); dsimp only at V
  rw [S,Nat.sqrt_eq'] at V; exact V rfl
private def U := Pell.Solution₁.mk (d:=109) 158070671986249 15140424455100 (by decide)
set_option maxRecDepth 32768 in
private lemma fund : Pell.IsFundamental U := by
  obtain ⟨f,h⟩ := Pell.IsFundamental.exists_of_not_isSquare (by decide : (0:ℤ)<109)
    (U.d_nonsquare_of_one_lt_x (by decide))
  obtain ⟨n,H⟩ := h.eq_pow_of_nonneg (a:=U) (by decide) (by decide)
  have Y := h.2.1; have X := h.1; have P := f.prop
  have l := excludeSmall 109 6000 (by decide +kernel) f.x f.y Y P
  have lt : n<3 := by
    by_contra! K; have M := h.y_strictMono.monotone (show (3:ℤ)≤(n:ℤ) by exact_mod_cast K)
    rw [zpow_natCast,← H] at M
    change (f^(3:ℕ)).y≤15140424455100 at M
    rw [show f^(3:ℕ)=f^2*f from pow_succ f 2,pow_two,Pell.Solution₁.y_mul,
      Pell.Solution₁.y_mul,Pell.Solution₁.x_mul] at M
    have B : (6001:ℤ)^3≤f.y^3 := pow_le_pow_left₀ (by decide) (by omega) 3
    nlinarith only [M,B,mul_nonneg (sq_nonneg f.x) Y.le]
  interval_cases n
  · have V := congrArg Pell.Solution₁.y H
    change (15140424455100:ℤ)=0 at V; contradiction
  · simpa only [H,pow_one] using h
  · have V := congrArg Pell.Solution₁.x H
    change (158070671986249:ℤ)=(f^2).x at V; rw [pow_two,Pell.Solution₁.x_mul] at V
    by_cases b : f.x≤8890182
    · have Z := pow_le_pow_left₀ (by omega : 0≤f.x) b 2; nlinarith only [P,V,Z]
    · have Z := pow_le_pow_left₀ (by decide : (0:ℤ)≤8890183) (by omega : 8890183≤f.x) 2
      nlinarith only [P,V,Z]

/-- **The least positive Pell solutions jump sharply at radicand 109.**
For $d=108,109,110$, the positive integer solutions $(x,y)$ of $x^2-dy^2=1$ with the
smallest $x$ and, at the same time, the smallest $y$ among all positive integer solutions are
$(1351,130)$, $(158070671986249,15140424455100)$ and $(21,2)$ respectively. In the
continued fraction of $\sqrt{109}$ (Mathlib's `GenContFract.of`), every partial numerator is
$1$ and the partial denominators after the integer part repeat the block
$2,3,1,2,4,1,6,6,1,4,2,1,3,2,20$ forever.
Its convergent at index $14$ (the integer part has index $0$) has numerator $8890182$ and
denominator $851525$, with $8890182^2-109\cdot851525^2=-1$, and its convergent at index
$29$ has numerator $158070671986249$ and denominator $15140424455100$. Squaring,
$8890182^2+109\cdot851525^2=158070671986249$ and $2\cdot8890182\cdot851525=15140424455100$.

Source: K. Conrad, [*Pell’s equation, I*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf),
§2, second table, p. 2, for the three least solutions. The continued-fraction and minimality
certificates are derived here. -/
public theorem least_pell_solutions_at_108_109_and_110 :
    let least (d X Y : ℤ) := X^2-d*Y^2=1 ∧ 0<X ∧ 0<Y ∧
      ∀ x y : ℤ, 0<x → 0<y → x^2-d*y^2=1 → X≤x ∧ Y≤y
    let g := GenContFract.of (Real.sqrt 109)
    least 108 1351 130 ∧ least 109 158070671986249 15140424455100 ∧ least 110 21 2 ∧
    (∀ n : ℕ, g.s.get? n=some ⟨1,(((![2,3,1,2,4,1,6,6,1,4,2,1,3,2,20] : Fin 15 → ℤ)
      ⟨n%15,by omega⟩ : ℤ):ℝ)⟩) ∧ (g.nums 14,g.dens 14)=(8890182,851525) ∧
    (g.nums 29,g.dens 29)=(158070671986249,15140424455100) ∧
    (8890182:ℤ)^2-109*851525^2= -1 ∧
    (8890182^2+109*851525^2,2*8890182*851525)=((158070671986249,15140424455100):ℤ × ℤ) := by
  refine ⟨⟨by decide,by decide,by decide,?_⟩,⟨by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,?_⟩,digit,?_,?_,by decide,by decide⟩
  · intro x y X Y E; have ly := excludeSmall 108 129 (by decide +kernel) x y Y E
    have S : (130:ℤ)^2≤y^2 := pow_le_pow_left₀ (by decide) (by omega) 2
    exact ⟨by nlinarith only [E,X,S,sq_nonneg (x-1351)],by omega⟩
  · intro x y X Y E; let b := Pell.Solution₁.mk x y E
    have Z : 1<b.x := by change 1<x; nlinarith [sq_nonneg (y-1)]
    exact ⟨fund.x_le_x (a:=b) Z,fund.y_le_y (a:=b) Z Y⟩
  · intro x y X Y E; have ly := excludeSmall 110 1 (by decide +kernel) x y Y E
    have S : (2:ℤ)^2≤y^2 := pow_le_pow_left₀ (by decide) (by omega) 2
    exact ⟨by nlinarith only [E,X,S,sq_nonneg (x-21)],by omega⟩
  · have T : pair 15=(8890182,851525) := by decide +kernel
    have H := cont 15; rw [T] at H
    change (((GenContFract.of r).contsAux 15).a,((GenContFract.of r).contsAux 15).b)=_
    rw [H]; norm_num
  · have T : pair 30=(158070671986249,15140424455100) := by decide +kernel
    have H := cont 30; rw [T] at H
    change (((GenContFract.of r).contsAux 30).a,((GenContFract.of r).contsAux 30).b)=_
    rw [H]; norm_num

end MetaMathlibExt
