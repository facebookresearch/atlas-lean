/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Finset

/-- **Exact divergence-cover radius for the noiseless finite alphabet.**
Cover $n>0$ point masses by $m$ probability distributions. The largest mass one can
simultaneously guarantee every symbol from at least one center is $1/d$, where $d$ is the
least integer with $md\ge n$. Hence the least worst forward KL radius is $\log d$ nats:
the divergence from a point mass to its chosen center is minus the log of its assigned
mass (infinite at zero). Consecutive blocks of $d$ symbols, wrapping the last if necessary,
attain the bound. Overlapping or nonuniform centers cannot improve it.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.23, pp. 178–179, relates a divergence cover of channel rows to
capacity. The exact integer covering profile for point masses is computed here in mass form.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem noiseless_kl_cover_radius (n m d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (short : m * (d - 1) < n) (room : n ≤ m * d) :
    IsGreatest {t : ℝ | ∃ Q : Fin m → Fin n → ℝ, (∀ j x, 0 ≤ Q j x) ∧
      (∀ j, ∑ x, Q j x = 1) ∧ ∀ x, ∃ j, t ≤ Q j x} (1/(d:ℝ)) := by
  classical
  let slot := fun (j : Fin m) (k : Fin d) => (⟨(j.val*d + k.val)%n,Nat.mod_lt _ hn⟩ : Fin n)
  let Q := fun (j : Fin m) (x : Fin n) => (∑ k, if slot j k = x then (1:ℝ) else 0) / d
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  constructor
  · refine ⟨Q,?_,?_,?_⟩
    · intro j x; exact div_nonneg (sum_nonneg (fun k _ => by split <;> norm_num)) dp.le
    · intro j; dsimp only [Q]; rw [←sum_div,sum_comm]; simp [dp.ne']
    · intro x
      have bound : x.val / d < m := (Nat.div_lt_iff_lt_mul hd).mpr (x.isLt.trans_le room)
      let j : Fin m := ⟨x.val/d,bound⟩; let k : Fin d := ⟨x.val%d,Nat.mod_lt _ hd⟩
      have yes : slot j k=x := by
        apply Fin.ext; change (x.val/d*d + x.val%d)%n = x.val
        rw [Nat.div_add_mod',Nat.mod_eq_of_lt x.isLt]
      refine ⟨j,div_le_div_of_nonneg_right ?_ dp.le⟩
      calc
        (1:ℝ) = (if slot j k = x then (1:ℝ) else 0) := by simp [yes]
        _ ≤ ∑ l, if slot j l=x then (1:ℝ) else 0 :=
          single_le_sum (f := fun l => if slot j l = x then (1:ℝ) else 0)
          (fun l (_ : l ∈ univ) => by split <;> norm_num) (mem_univ k)
  · rintro t ⟨P,pos,norm,cover⟩; let f := fun x => (cover x).choose
    have bound : Fintype.card (Fin m) * (d-1) < Fintype.card (Fin n) := by simpa using short
    obtain ⟨j,large⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f bound
    let S := univ.filter fun x => f x=j
    have count : d ≤ S.card := by change d-1 < S.card at large; omega
    have sumBound : (S.card:ℝ)*t ≤ 1 := calc
      _ = ∑ _x ∈ S, t := by simp
      _ ≤ ∑ x ∈ S, P j x := sum_le_sum fun x hx => by
        have win := (cover x).choose_spec; change t ≤ P (f x) x at win
        rwa [(mem_filter.mp hx).2] at win
      _ ≤ ∑ x, P j x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos j i)
      _ = 1 := norm j
    by_contra! high; have positive : 0 < t := (one_div_pos.mpr dp).trans high
    have realCount : (d:ℝ) ≤ S.card := by exact_mod_cast count
    have big := (div_lt_iff₀ dp).mp high
    nlinarith only [sumBound,big,mul_le_mul_of_nonneg_right realCount positive.le]

end InformationTheory
