/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Three reduction cycles with one multiplier at discriminant 229 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private noncomputable def alpha (x : (ℤ × ℤ)) : ℝ :=
  ((x.1 : ℝ) + Real.sqrt 229) / x.2

private def red (x : (ℤ × ℤ)) : Prop :=
  Odd x.1 ∧
    0 < x.2 ∧
      Even x.2 ∧
        2 * x.2 ∣ 229 - x.1 ^ 2 ∧
          1 < alpha x ∧
            -1 < ((x.1 : ℝ) - Real.sqrt 229) / x.2 ∧ ((x.1 : ℝ) - Real.sqrt 229) / x.2 < 0

private noncomputable def a (x : (ℤ × ℤ)) : ℤ :=
  ⌊alpha x⌋

private noncomputable def nextP (x : (ℤ × ℤ)) : ℤ × ℤ :=
  let t := a x * x.2 - x.1;
  (t, (229 - t ^ 2) / x.2)

private def pts : Fin 7 → ℤ × ℤ :=
  ![(7, 10), (13, 6), (11, 18), (7, 18), (11, 6), (13, 10), (15, 2)]

private def nxt : Fin 7 → Fin 7 :=
  ![1, 2, 0, 4, 5, 3, 6]

private def digit : Fin 7 → ℤ :=
  ![2, 4, 1, 1, 4, 2, 15]

private def cyc : Fin 3 → List (Fin 7) :=
  ![[0, 1, 2], [3, 4, 5], [6]]

private def U (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![t, 1; 1, 0]

private def prodM : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![11, 9; 5, 4], !![11, 5; 9, 4], !![15, 1; 1, 0]]

private theorem rt : 15 < Real.sqrt 229 ∧ Real.sqrt 229 < 16 ∧ (Real.sqrt 229) ^ 2 = 229 := by
  have z := Real.sq_sqrt (show (0 : ℝ) ≤ 229 by norm_num);
  have p := Real.sqrt_nonneg (229 : ℝ); exact ⟨by nlinarith, by nlinarith, z⟩

private theorem complete (p q : ℤ) : red (p, q) ↔ ∃ i : Fin 7, (p, q) = pts i := by
  constructor
  · rintro ⟨od, qp, ev, dv, lo, l, r⟩; change Odd p at od; change 0 < q at qp;
    change Even q at ev; change 2 * q ∣ 229 - p ^ 2 at dv;
    have pos : (0 : ℝ) < q := by exact_mod_cast qp
    change 1 < ((p : ℝ) + Real.sqrt 229) / q at lo; rw [lt_div_iff₀ pos] at lo l;
    rw [div_lt_iff₀ pos] at r; dsimp only at lo l r; obtain ⟨low, high, _⟩ := rt
    have lowp : (0 : ℝ) < p := by linarith
    have highp : (p : ℝ) < 16 := by linarith
    have u : (q : ℝ) < p + 16 := by linarith
    have v : (15 : ℝ) < p + q := by linarith
    have p0 : 0 < p := by exact_mod_cast lowp
    have p1 : p < 16 := by exact_mod_cast highp
    have q1 : q < p + 16 := by exact_mod_cast u
    have q2 : 15 < p + q := by exact_mod_cast v
    let i : Fin 16 := ⟨p.toNat, by omega⟩; let j : Fin 32 := ⟨q.toNat, by omega⟩;
    have pi : (i.val : ℤ) = p := Int.toNat_of_nonneg p0.le;
    have qj : (j.val : ℤ) = q := Int.toNat_of_nonneg qp.le
    have h :
      ∀ i : Fin 16,
        ∀ j : Fin 32,
          let p : ℤ := i.val;
          let q : ℤ := j.val;
          Odd p →
            0 < q →
              Even q →
                2 * q ∣ 229 - p ^ 2 → q < p + 16 → 15 < p + q → ∃ t : Fin 7, (p, q) = pts t :=
      by decide +kernel
    have hh := h i j; dsimp only at hh; rw [pi, qj] at hh; exact hh od qp ev dv q1 q2
  · rintro ⟨i, e⟩;
    have good : ∀ i : Fin 7, red (pts i) := by
      intro i; obtain ⟨l, r, _⟩ := rt; unfold red
      refine
        ⟨(by decide +kernel : ∀ i : Fin 7, Odd (pts i).1) i,
          (by decide +kernel : ∀ i : Fin 7, 0 < (pts i).2) i,
          (by decide +kernel : ∀ i : Fin 7, Even (pts i).2) i,
          (by decide +kernel : ∀ i : Fin 7, 2 * (pts i).2 ∣ 229 - (pts i).1 ^ 2) i, ?_⟩
      fin_cases i <;> norm_num [alpha, pts] <;> constructor <;>
        first
        | linarith
        | constructor <;> linarith
    rw [e]; exact good _

private theorem qOK (i : Fin 7) : a (pts i) = digit i := by
  apply Int.floor_eq_iff.mpr
  obtain ⟨l, h, _⟩ := rt;
  fin_cases i <;> norm_num [alpha, pts, digit] <;> constructor <;> linarith

private theorem cycle (i : Fin 7) : nextP (pts i) = pts (nxt i) := by
  unfold nextP; rw [qOK]
  exact
    (by decide +kernel :
        ∀ i : Fin 7,
          let x := pts i;
          let t := digit i * x.2 - x.1;
          (t, (229 - t ^ 2) / x.2) = pts (nxt i))
      i

private theorem productR (j : Fin 3) :
    ((cyc j).map (fun i ↦ alpha (pts i))).prod = (15 + Real.sqrt 229) / 2 := by
  have e := rt.2.2;
  fin_cases j <;> norm_num [cyc, pts, alpha] <;>
    linear_combination (norm := ring_nf) (Real.sqrt 229 + 31) * e / 1080

/-- **Three reduction cycles with one multiplier at discriminant 229**

Let $D=229$. Write $\alpha=(p+\sqrt D)/q$ with $p$ odd, $q>0$ even, $2q\mid D-p^2$,
$\alpha>1$, and $-1<(p-\sqrt D)/q<0$. Put $a=\lfloor\alpha\rfloor$,
$p'=aq-p$ and $q'=(D-(p')^2)/q$. The seven reduced states form three cycles:
$(7,10),(13,6),(11,18)$; $(7,18),(11,6),(13,10)$; and the fixed state $(15,2)$.
Their partial quotients are $(2,4,1)$, $(1,4,2)$ and $(15)$.
The respective products of $\begin{pmatrix}a&1\\1&0\end{pmatrix}$ are
$\begin{pmatrix}11&9\\5&4\end{pmatrix}$, $\begin{pmatrix}11&5\\9&4\end{pmatrix}$,
and $\begin{pmatrix}15&1\\1&0\end{pmatrix}$. Around each cycle the complete quotients multiply
to $(15+\sqrt{229})/2$, whose norm is $-1$.

Source: Andrew Granville, *On the research contributions of Hugh C. Williams*, in *High Primes
and Misdemeanours: Lectures in Honour of the 60th Birthday of Hugh Cowie Williams*, Fields Inst.
Commun. 41, AMS, 2004, pp. 197–216, DOI 10.1090/fic/041/16 (not read; unverified), read in the
[author manuscript](https://dms.umontreal.ca/~andrew/PDF/HCWilliams.pdf#page=12), pp. 12–13,
the reduction recurrence and complete quotients.
The exhaustive cycles and their common multiplier at discriminant 229 are derived here. -/
public theorem
  three_reduction_cycles_with_one_multiplier_at_discriminant_two_hundred_twenty_nine :
    let alpha (x : (ℤ × ℤ)) : ℝ := ((x.1 : ℝ) + Real.sqrt 229) / x.2
    let red (x : (ℤ × ℤ)) : Prop :=
      Odd x.1 ∧
        0 < x.2 ∧
          Even x.2 ∧
            2 * x.2 ∣ 229 - x.1 ^ 2 ∧
              1 < alpha x ∧
                -1 < ((x.1 : ℝ) - Real.sqrt 229) / x.2 ∧ ((x.1 : ℝ) - Real.sqrt 229) / x.2 < 0
    let a (x : (ℤ × ℤ)) : ℤ := ⌊alpha x⌋
    let nextP (x : (ℤ × ℤ)) : ℤ × ℤ :=
      let t := a x * x.2 - x.1;
      (t, (229 - t ^ 2) / x.2)
    let pts : Fin 7 → ℤ × ℤ :=
      ![(7, 10), (13, 6), (11, 18), (7, 18), (11, 6), (13, 10), (15, 2)]
    let nxt : Fin 7 → Fin 7 := ![1, 2, 0, 4, 5, 3, 6]
    let digit : Fin 7 → ℤ := ![2, 4, 1, 1, 4, 2, 15]
    let cyc : Fin 3 → List (Fin 7) := ![[0, 1, 2], [3, 4, 5], [6]]
    let U (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![t, 1; 1, 0]
    let prodM : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![!![11, 9; 5, 4], !![11, 5; 9, 4], !![15, 1; 1, 0]]
    (∀ p q : ℤ, red (p, q) ↔ ∃ i : Fin 7, (p, q) = pts i) ∧
      Function.Injective pts ∧
        (∀ i : Fin 7, a (pts i) = digit i ∧ nextP (pts i) = pts (nxt i)) ∧
          (∀ j : Fin 3,
              ((cyc j).map (fun i ↦ U (digit i))).prod = prodM j ∧
                ((cyc j).map (fun i ↦ alpha (pts i))).prod = (15 + Real.sqrt 229) / 2) ∧
            ((15 + Real.sqrt 229) / 2) * ((15 - Real.sqrt 229) / 2) = -1 := by
  intro alpha red a nextP pts nxt digit cyc U prodM
  refine
    ⟨complete, by unfold Function.Injective; decide +kernel, fun i ↦ ⟨qOK i, cycle i⟩, ?_, ?_⟩
  · intro j;
    exact
      ⟨(by decide +kernel :
            ∀ j : Fin 3,
              ((MetaMathlibExt.cyc j).map
                    (fun i ↦ MetaMathlibExt.U (MetaMathlibExt.digit i))).prod =
                MetaMathlibExt.prodM j)
          j,
        productR j⟩
  · linear_combination -rt.2.2 / 4

end MetaMathlibExt
