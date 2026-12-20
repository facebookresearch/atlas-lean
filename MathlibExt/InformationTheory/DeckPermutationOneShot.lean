/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Optimal one-reveal communication by permuting a deck.**
Let $M$ and $D$ be finite types, let $m$ be the number of elements of $M$, and let $p$ be any
real weight on the positions $M \times D$, grouped into the blocks $\{i\} \times D$. Suppose a
real number $t$ separates a designated block $b$: $p(b,j) \ge t$ for every $j$, and
$p(i,j) \le t$ for every $i \ne b$ and every $j$. An encoder chooses a permutation $\pi_i$ of
the positions for each message $i$, a decoder is a map $g$ from positions to messages, and the
score is $\sum_y p(\pi_{g(y)}(y))$. The greatest score over all encoders and decoders is $m$
times the sum of the weights in block $b$ (zero when $D$ is empty). When the weights are
nonnegative and sum to one, the score divided by $m$ is the mean success probability for
equiprobable messages.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.11, pp. 463–464, permits reordering a deck with a known
selection law and asks about asymptotic communication. The exact one-use optimum for a
message count dividing the deck size is derived here, not the asymptotic capacity.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem deck_permutation_one_shot {M D : Type*} [Fintype M] [Fintype D]
    (b : M) (p : M × D → ℝ) (t : ℝ) (inside : ∀ j, t ≤ p (b, j))
    (outside : ∀ i, i ≠ b → ∀ j, p (i, j) ≤ t) :
    let score := fun (order : M → Equiv.Perm (M × D)) (decode : M × D → M) =>
      ∑ y, p (order (decode y) y)
    IsGreatest {v | ∃ order decode, score order decode = v}
      ((Fintype.card M : ℝ) * ∑ j, p (b, j)) := by
  classical
  intro score
  let enc := fun i => Equiv.prodCongr (Equiv.swap i b) (Equiv.refl D)
  refine ⟨⟨enc,Prod.fst,?_⟩,?_⟩
  · dsimp only [score]; rw [Fintype.sum_prod_type]; simp [enc,nsmul_eq_mul]
  · rintro _ ⟨π,g,rfl⟩
    let excess := fun y : M × D => max (p y - t) 0
    have all (i : M) : (∑ y, excess (π i y)) = ∑ j, (p (b, j)-t) := by
      rw [Equiv.sum_comp, Fintype.sum_prod_type, sum_eq_single b]
      · exact sum_congr rfl (fun j _ => max_eq_left (sub_nonneg.mpr (inside j)))
      · intro k _ ne; apply sum_eq_zero; intro j _
        exact max_eq_right (sub_nonpos.mpr (outside k ne j))
      · simp
    have pt y : p (π (g y) y) ≤ t + ∑ i, excess (π i y) := by
      have h := single_le_sum (fun i (_ : i ∈ univ) => le_max_right (p (π i y) - t) 0)
        (mem_univ (g y))
      have e := le_max_left (p (π (g y) y)-t) 0
      change max (p (π (g y) y)-t) 0 ≤ ∑ i, excess (π i y) at h
      linarith only [e,h]
    calc
      score π g ≤ ∑ y, (t + ∑ i, excess (π i y)) := sum_le_sum fun y _ => pt y
      _ = _ := by
        rw [sum_add_distrib,sum_comm (f := fun y i => excess (π i y))]; simp_rw [all]
        simp only [sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
        ring

end InformationTheory
