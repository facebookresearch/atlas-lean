/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Repeated seat loss under the largest-remainder rule -/

@[expose] public section
namespace MathlibExt.GameTheory.RemainderSeatRun
open Finset

/-- **Seats from integer quotas and the largest remainders.** For a house of size $h$
give each party the integer part of its quota, then use one spare seat on each of the
largest remainders. The formula counts parties with strictly larger remainder; it
is used below only on positive vote totals and with pairwise distinct remainders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, treats a rule as
an aggregator. The seat calculation and the consecutive-house experiment are specified here. -/
def seats (A : Fin 3 → ℕ) (h : ℕ) (i : Fin 3) :=
  let T := ∑ j, A j; let base := fun j => h * A j / T; let rem := fun j => h * A j % T
  base i + if (univ.filter fun j => rem i<rem j).card < h-∑ j, base j then 1 else 0

/-- **Adding one seat can repeatedly expel the same party without any ties.**
For every positive $n$ choose *one* electorate with three strictly ordered vote
totals. For $n$ successive odd/even pairs of house sizes the smallest party wins a
seat at the odd size but none in the larger even house. The same party keeps returning
at the next odd size whenever the run continues. All three remainders are different
at every tested house size; no choice among tied remainders affects the oscillation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns converting
votes into outcomes. The repeated expulsion at adjacent sizes is constructed here. -/
theorem oscillate (n : ℕ) (live : 0 < n) : ∃ A : Fin 3 → ℕ, 0<A 2 ∧ A 2<A 0 ∧ A 0<A 1 ∧
    ∃ start : ℕ,∀ j<n, let k := start + j; let odd := 2 * k + 1; let even := odd + 1
      seats A odd 2=1 ∧ seats A even 2=0 ∧
        Function.Injective (fun i => odd * A i % (∑ t, A t)) ∧
        Function.Injective (fun i => even * A i % (∑ t, A t)) := by
  let M := 110 * n + 10; let A : Fin 3 → ℕ := ![M, M + 1, 4]
  let T := 2 * M + 5; have tp : 0<T := by dsimp [T]; omega
  have total : (∑ i, A i)=T := by simp [Fin.sum_univ_three, A, T]; omega
  refine ⟨A, by dsimp [A]; decide, by dsimp [A, M]; omega, by dsimp [A]; omega, 12 * n + 2, ?_⟩
  intro j jn k odd even
  have facts : 5 * k<M ∧ M<11 * k ∧ 13 * k + 13<2 * M := by dsimp [M, k]; omega
  let a := M - 5 * k; let b := M + 1 - 3 * k; let c := 8 * k + 4
  let d := T - 5 * (k + 1); let e := T - 3 * (k + 1); let f := 8 * (k + 1)
  have oo : a<b ∧ b<c ∧ c<T := by dsimp [a, b, c, T, M, k]; omega
  have ee : f<d ∧ d<e ∧ e<T := by dsimp [d, e, f, T, M, k]; omega
  have ha : a + 5 * k=M := by dsimp [a]; omega
  have hb : b + 3 * k=M + 1 := by dsimp [b]; omega
  have hd : d + 5 * (k + 1)=T := by dsimp [d, T] at *; omega
  have he : e + 3 * (k + 1)=T := by dsimp [e, T] at *; omega
  have od0 : odd * A 0=k * T + a := by
    change (2 * k + 1) * M=k * (2 * M + 5) + a; nlinarith only [ha]
  have od1 : odd * A 1=k * T + b := by
    change (2 * k + 1) * (M + 1)=k * (2 * M + 5) + b; nlinarith only [hb]
  have od2 : odd * A 2=0 * T + c := by dsimp [A, odd, c]; ring
  have ev0 : even * A 0=k * T + d := by
    change (2 * k + 1 + 1) * M=k * (2 * M + 5) + d; dsimp only [T] at hd; nlinarith only [hd]
  have ev1 : even * A 1=k * T + e := by
    change (2 * k + 1 + 1) * (M + 1)=k * (2 * M + 5) + e; dsimp only [T] at he; nlinarith only [he]
  have ev2 : even * A 2=0 * T + f := by dsimp [A, even, odd, f]; ring
  have qr x u v (id : x=u * T + v) (lt : v<T) : x / T=u ∧ x % T=v := by
    rw [id, Nat.mul_comm u T, Nat.mul_add_div tp, Nat.div_eq_of_lt lt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt lt]; simp
  have x0 := qr _ _ _ od0 (by omega); have x1 := qr _ _ _ od1 (by omega)
  have x2 := qr _ _ _ od2 (by omega); have y0 := qr _ _ _ ev0 (by omega)
  have y1 := qr _ _ _ ev1 ee.2.2; have y2 := qr _ _ _ ev2 (by omega)
  have no : (univ.filter fun i => odd * A 2 % T<odd * A i % T)=∅ := by
    ext i; fin_cases i <;> simp [x0.2, x1.2, x2.2] <;> omega
  have two : (univ.filter fun i => even * A 2 % T<even * A i % T)={0, 1} := by
    ext i; fin_cases i <;> simp [y0.2, y1.2, y2.2] <;> omega
  have inj (f : Fin 3 → ℕ) (ab : f 0≠f 1) (ac : f 0≠f 2) (bc : f 1≠f 2) :
      Function.Injective f := by
    intro i j h; fin_cases i <;> fin_cases j
    · rfl
    · exact (ab h).elim
    · exact (ac h).elim
    · exact (ab h.symm).elim
    · rfl
    · exact (bc h).elim
    · exact (ac h.symm).elim
    · exact (bc h.symm).elim
    · rfl
  have calcSeat h (q0 q1 q2 : ℕ) (x : h * A 0 / T=q0) (y : h * A 1 / T=q1) (z : h * A 2 / T=q2) :
      seats A h 2=q2+
        (if (univ.filter fun j => h * A 2 % T<h * A j % T).card<h - (q0 + q1 + q2) then 1
          else 0) := by
    simp only [seats, total]; rw [Fin.sum_univ_three, x, y, z]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [calcSeat _ _ _ _ x0.1 x1.1 x2.1, no, card_empty]
    dsimp [odd]; split_ifs <;> omega
  · rw [calcSeat _ _ _ _ y0.1 y1.1 y2.1, two]
    have pair : ( {0, 1} : Finset (Fin 3)).card=2 := by decide
    rw [pair]; dsimp [even, odd]; split_ifs <;> omega
  · rw [total]; apply inj
    · exact (x0.2.trans_lt (oo.1.trans_eq x1.2.symm)).ne
    · exact (x0.2.trans_lt ((oo.1.trans oo.2.1).trans_eq x2.2.symm)).ne
    · exact (x1.2.trans_lt (oo.2.1.trans_eq x2.2.symm)).ne
  · rw [total]; apply inj
    · exact (y0.2.trans_lt (ee.2.1.trans_eq y1.2.symm)).ne
    · exact (y2.2.trans_lt (ee.1.trans_eq y0.2.symm)).ne'
    · exact (y2.2.trans_lt ((ee.1.trans ee.2.1).trans_eq y1.2.symm)).ne'


end MathlibExt.GameTheory.RemainderSeatRun
