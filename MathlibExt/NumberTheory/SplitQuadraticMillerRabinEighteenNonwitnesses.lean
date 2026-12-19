/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.NormNum

/-! # Strong probable-prime bases for a split quadratic over the field of seven elements -/

namespace MetaMathlibExt
open Polynomial Finset

private abbrev K := ZMod 7
private noncomputable abbrev f : K[X] := X*(X-1)
private noncomputable abbrev a (v : K × K) := C v.1+C v.2*X
private abbrev pass (v : K × K) := f ∣ a v^3-1 ∨ ∃ i : Fin 4, f ∣ a v^(2^i.val*3)+1
private abbrev signs (v : K × K) :=
  (v.1∈({1,2,4}:Finset K) ∧ v.1+v.2∈({1,2,4}:Finset K)) ∨
    (v.1∈({3,5,6}:Finset K) ∧ v.1+v.2∈({3,5,6}:Finset K))

private lemma divides (F : K[X]) : f∣F ↔ F.eval 0=0 ∧ F.eval 1=0 := by
  have cop := isCoprime_X_sub_C_of_isUnit_sub (R:=K) (a:=0) (b:=1) (by simp)
  have A : X ∣ F ↔ F.eval 0=0 := by simpa using (@dvd_iff_isRoot K 0 _ F)
  have B : X-1 ∣ F ↔ F.eval 1=0 := by simpa using (@dvd_iff_isRoot K 1 _ F)
  have h : IsCoprime (X:K[X]) (X-1) := by simpa using cop
  exact ⟨fun d ↦ ⟨A.mp (dvd_trans (dvd_mul_right ..) d),B.mp (dvd_trans (dvd_mul_left ..) d)⟩,
    fun ⟨x,y⟩ ↦ h.mul_dvd (A.mpr x) (B.mpr y)⟩

private lemma criterion (v : K × K) : pass v ↔ signs v := by
  simp only [pass,divides,eval_sub,eval_add,eval_pow,eval_one,a,eval_C,eval_mul,eval_X,mul_zero,
    add_zero,mul_one,signs]
  revert v; decide +kernel

open Classical in
/-- **Exactly eighteen nonzero bases pass the split-quadratic Miller–Rabin test over seven.**
Work over $\mathbb F_7$ modulo $f=T(T-1)$, and call $P=a+bT$ (with $a,b\in\mathbb F_7$) a
nonwitness when $f$ divides $P^3-1$ or $P^{3\cdot2^j}+1$ for some $0\le j\le3$ (note
$49-1=2^4\cdot3$). For every $a,b$, the polynomial $P$ is a nonwitness exactly when its values $a$
at zero and $a+b$ at one are both in $\{1,2,4\}$ or both in $\{3,5,6\}$. Among the $48$ nonzero
choices of $(a,b)$, exactly $18$ are nonwitnesses, a fraction $18/48=3/8$, and the other $30$ are
witnesses, a fraction $30/48=5/8$.

Source: K. Conrad, [*Irreducibility tests in Fp[T]*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/irredtestFpT.pdf),
Example 5.5, p. 8. -/
public theorem split_quadratic_miller_rabin_eighteen_nonwitnesses :
    let f : (ZMod 7)[X] := X * (X - 1)
    let P (v : ZMod 7 × ZMod 7) := C v.1 + C v.2 * X
    let good (v : ZMod 7 × ZMod 7) :=
      f ∣ P v ^ 3 - 1 ∨ ∃ i : Fin 4, f ∣ P v ^ (2 ^ i.val * 3) + 1
    let S := (univ : Finset (ZMod 7 × ZMod 7)).erase 0
    (∀ v, good v ↔
      (v.1 ∈ ({1,2,4} : Finset (ZMod 7)) ∧ v.1 + v.2 ∈ ({1,2,4} : Finset (ZMod 7))) ∨
      (v.1 ∈ ({3,5,6} : Finset (ZMod 7)) ∧ v.1 + v.2 ∈ ({3,5,6} : Finset (ZMod 7)))) ∧
    S.card = 48 ∧ (S.filter good).card = 18 ∧ (S.filter fun v ↦ ¬good v).card = 30 ∧
    ((S.filter good).card : ℚ) / S.card = 3 / 8 ∧
      ((S.filter fun v ↦ ¬good v).card : ℚ) / S.card = 5 / 8 := by
  classical
  let S := (univ : Finset (K × K)).erase 0
  have all : S.card=48 := by decide +kernel
  have pos : (S.filter pass).card=18 := by
    rw [filter_congr (fun v _ ↦ criterion v)]; decide +kernel
  have tot := card_filter_add_card_filter_not (s:=S) pass
  have neg : (S.filter (fun v ↦ ¬pass v)).card=30 := by omega
  exact ⟨criterion,all,pos,neg,by rw [pos,all]; norm_num,by rw [neg,all]; norm_num⟩

end MetaMathlibExt
