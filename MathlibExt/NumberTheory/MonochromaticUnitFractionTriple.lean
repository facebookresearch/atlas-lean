/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.CharZero
import MathlibExt.Combinatorics.SchurRamsey

/-!
# Monochromatic unit fraction sums

Every finite colouring of the positive integers has three distinct positive integers $a$, $b$, $c$
of the same colour with $1/a = 1/b + 1/c$. We colour each input $x$ by the colour of $L/x$ and the
parity of the exponent of $2$ in $x$. Schur's theorem gives a triple with distinct summands, and the
factorial $L$ of the Schur bound provides the common multiple for Brown and Rödl's reciprocal
construction.

## References

- Tom C. Brown and Voijtech Rödl, *Monochromatic solutions to equations with unit fractions*,
  Bulletin of the Australian Mathematical Society 43 (1991), 387–392, Corollary 2.3 with $n = 2$
  and numerator $1$. The reciprocal construction is from Theorem 2.1.
  https://doi.org/10.1017/S0004972700029221
- R. Rado, *Studien zur Kombinatorik*, Mathematische Zeitschrift 36 (1933), 424–480, supplies
  the partition-regularity result used by Brown and Rödl in Corollary 2.2. Here we use Schur's
  theorem instead, via `MetaMathlibExt.schur_ramsey` in `MathlibExt.Combinatorics.SchurRamsey`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MonochromaticUnitFractionErdosProblem303Wanted

/-- Erdős Problem 303: in every colouring of the positive integers with finitely many (`k`)
colours there are distinct positive integers `a, b, c` of one colour with `1/a = 1/b + 1/c`. -/
def monochromaticUnitFractionTriple : Prop :=
  ∀ (k : ℕ) (colour : ℕ → Fin k), ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    colour a = colour b ∧ colour a = colour c ∧ (1 : ℚ) / a = 1 / b + 1 / c

/--
Resolved true: Brown and Rödl proved that every finite colouring of the positive integers has a
monochromatic solution of `1/a = 1/b + 1/c` with `a, b, c` distinct. erdosproblems.com/303 lists the
problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #303,
https://www.erdosproblems.com/303 (status PROVED (LEAN)); P. Erdős and R. L. Graham, Old and new
problems and results in combinatorial number theory (1980), p. 37; resolution: T. C. Brown and V.
Rödl, Monochromatic solutions to equations with unit fractions, Bull. Austral. Math. Soc. (1991),
387-392, erdosproblems.com/303: the colouring version is true, as proved by Brown and Rödl,
https://www.erdosproblems.com/303.
-/
theorem monochromaticUnitFractionTriple_holds : monochromaticUnitFractionTriple := by
  intro k colour
  have hcard : 0 < Fintype.card (Fin k × Fin 2) := Fintype.card_pos_iff.mpr ⟨(colour 0, 0)⟩
  obtain ⟨S, hS⟩ := MetaMathlibExt.schur_ramsey _ hcard
  let q (n : ℕ) := S.factorial / n
  let refined (n : ℕ) : Fin k × Fin 2 :=
    (colour (q n), ⟨n.factorization 2 % 2, Nat.mod_lt _ (by decide)⟩)
  let e := Fintype.equivFin (Fin k × Fin 2)
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hsum⟩ := hS (fun n => e (refined n))
  have hxy' : refined x = refined y := e.injective hxy
  have hxz' : refined x = refined z := e.injective hxz
  have hxpos : 0 < x := (Finset.mem_Icc.mp hx).1
  have hypos : 0 < y := (Finset.mem_Icc.mp hy).1
  -- If the summands coincide, doubling the first toggles the parity of its exponent of 2.
  have hne : x ≠ y := by
    intro heq
    have hpar := congrArg (fun p : Fin k × Fin 2 => p.2.val) hxz'
    change x.factorization 2 % 2 = z.factorization 2 % 2 at hpar
    have hzdouble : z = 2 * x := by omega
    rw [hzdouble, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hxpos.ne',
      Finsupp.add_apply, Nat.prime_two.factorization_self] at hpar
    omega
  have hdvd {n : ℕ} (hn : n ∈ Finset.Icc 1 S) : n ∣ S.factorial :=
    Nat.dvd_factorial (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  have hqpos {n : ℕ} (hn : n ∈ Finset.Icc 1 S) : 0 < q n :=
    Nat.div_pos (Nat.le_of_dvd S.factorial_pos (hdvd hn)) (Finset.mem_Icc.mp hn).1
  have hqinj {m n : ℕ} (hm : m ∈ Finset.Icc 1 S) (hn : n ∈ Finset.Icc 1 S)
      (heq : q m = q n) : m = n := by
    calc
      m = S.factorial / q m := (Nat.div_div_self (hdvd hm) S.factorial_ne_zero).symm
      _ = S.factorial / q n := congrArg (fun d => S.factorial / d) heq
      _ = n := Nat.div_div_self (hdvd hn) S.factorial_ne_zero
  have hrecip {n : ℕ} (hn : n ∈ Finset.Icc 1 S) : (1 : ℚ) / (q n : ℚ) = n / (S.factorial : ℚ) := by
    have hL : (S.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr S.factorial_ne_zero
    have hqn : (q n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hqpos hn).ne'
    have hmul : q n * n = S.factorial := Nat.div_mul_cancel (hdvd hn)
    rw [div_eq_div_iff hqn hL, one_mul, mul_comm, ← Nat.cast_mul, hmul]
  have hcxz : colour (q x) = colour (q z) := congrArg Prod.fst hxz'
  have hcxy : colour (q x) = colour (q y) := congrArg Prod.fst hxy'
  refine ⟨q z, q x, q y, hqpos hz, hqpos hx, hqpos hy, ?_, ?_, ?_,
    hcxz.symm, hcxz.symm.trans hcxy, ?_⟩
  · intro h
    have := hqinj hz hx h
    omega
  · intro h
    have := hqinj hz hy h
    omega
  · exact fun h => hne (hqinj hx hy h)
  · rw [hrecip hz, hrecip hx, hrecip hy, ← add_div, ← Nat.cast_add, hsum]

end MathlibExt.NumberTheory.MonochromaticUnitFractionErdosProblem303Wanted
