/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WieferichNineCubes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# The second nine-cube witness

Every cube in a representation of 239 has base at most six. Counting summands of each size
leaves a small bounded integer problem; no search over ordered tuples is needed.

## References

* R. C. Vaughan and T. D. Wooley, *Waring's Problem: A Survey*, §4, final paragraph, p. 5,
  <https://personal.science.psu.edu/rcv4/personal/Publications/vaughan.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset WieferichNineCubesWanted.NumberTheory

private lemma certificate : ∀ b c : Fin 9, ∀ d : Fin 4, ∀ e f : Fin 2,
    let T := 8*b.val + 27*c.val + 64*d.val + 125*e.val + 216*f.val
    T ≤ 239 → 8 < 239 - T + b.val + c.val + d.val + e.val + f.val := by decide +kernel

/-- **239 needs nine positive cubes.** The least natural number $s$ for which there are natural
numbers $x_1, \dots, x_s$ with $239 = x_1^3 + \dots + x_s^3$ is $s = 9$. Zeros are allowed among
the $x_i$: a sum of $s$ such cubes is a sum of at most $s$ positive cubes.

Source: R. C. Vaughan and T. D. Wooley, *Waring's Problem: A Survey*, §4, final paragraph,
p. 5, <https://personal.science.psu.edu/rcv4/personal/Publications/vaughan.pdf>, which reports,
as part of a stronger result of Dickson, that $239$ is not a sum of eight cubes of natural
numbers; the representation of $239$ as a sum of nine cubes is derived here. -/
public theorem isLeast_nine_cubes_239 : IsLeast {s : ℕ | IsSumOfCubes s 239} 9 := by
  constructor
  · exact ⟨![1,1,1,3,3,3,3,4,4], by decide +kernel⟩
  · rintro s ⟨x,hx⟩; by_contra! h
    have bound (i : Fin s) : x i < 7 := by
      have hi := single_le_sum (f := fun j : Fin s ↦ x j ^ 3)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      by_contra! hv; have hh := Nat.pow_le_pow_left hv 3; omega
    let v (i : Fin s) : Fin 7 := ⟨x i, bound i⟩
    let C (j : Fin 7) := (univ.filter (fun i ↦ v i = j)).card
    have regroup (f : Fin 7 → ℕ) : (∑ i : Fin s, f (v i)) = ∑ j : Fin 7, C j * f j := by
      calc _ = ∑ i : Fin s, ∑ j : Fin 7, if v i = j then f j else 0 := by simp
           _ = _ := by
             rw [sum_comm]; apply sum_congr rfl; intro j _
             rw [← sum_filter]; simp [C]
    have hc := regroup (fun _ ↦ 1)
    have ht := regroup (fun j ↦ j.val ^ 3)
    change (∑ i, (x i)^3) = _ at ht
    rw [hx] at ht
    norm_num [Fin.sum_univ_succ] at hc ht
    have hh := certificate ⟨C 2, by omega⟩ ⟨C 3, by omega⟩ ⟨C 4, by omega⟩
      ⟨C 5, by omega⟩ ⟨C 6, by omega⟩
    dsimp only at hh; omega

end MathlibExt.NumberTheory
