/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import MathlibExt.Probability.ProbabilityMassFunction.Marginal

open scoped BigOperators ENNReal

namespace InformationTheory

-- Summing over replacements of coordinate i removes just its normalized row.
private lemma sum_replaced_product {B : Type*} [Fintype B] {n : ℕ}
    (r : Fin n → PMF B) (y : Fin n → B) (i : Fin n) :
    (∑ b : B, ∏ j, r j (Function.update y i b j)) =
      ∏ j ∈ Finset.univ.erase i, r j (y j) := by
  classical
  let rest := ∏ j ∈ Finset.univ.erase i, r j (y j)
  have hs : (∑ b, r i b) = 1 := by
    simpa only [tsum_fintype] using (r i).tsum_coe
  have hterm (b : B) :
      (∏ j, r j (Function.update y i b j)) = r i b * rest := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => r j (Function.update y i b j)) (Finset.mem_univ i),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  calc
    _ = ∑ b, r i b * rest := Finset.sum_congr rfl fun b _ => hterm b
    _ = rest := by rw [← Finset.sum_mul, hs, one_mul]

-- No normalization or cancellation is needed in this direction. Marginalize
-- the first letter, inherit the local equations on the tail, then restore it.
private lemma reconstruct_from_local {B : Type*} [Fintype B] (n : ℕ) :
    ∀ (f : (Fin n → B) → ℝ≥0∞) (r : Fin n → B → ℝ≥0∞),
      (∀ y i, f y = r i (y i) * ∑ b : B, f (Function.update y i b)) →
      ∀ y, f y = (∑ z, f z) * ∏ i, r i (y i) := by
  classical
  induction n with
  | zero =>
      intro f r _ y
      have hs : (∑ z, f z) = f y := by
        rw [Fintype.sum_unique]; exact congrArg f (Subsingleton.elim _ _)
      rw [hs];simp
  | succ n ih =>
      intro f r h y
      let g : (Fin n → B) → ℝ≥0∞ := fun z => ∑ a : B, f (Fin.cons a z)
      have hhead (a : B) (z : Fin n → B) :
          f (Fin.cons a z) = r 0 a * g z := by
        simpa only [g, Fin.cons_zero, Fin.update_cons_zero] using h (Fin.cons a z) 0
      have htail (z : Fin n → B) (i : Fin n) :
          g z = r i.succ (z i) * ∑ b : B, g (Function.update z i b) := by
        calc
          _ = ∑ a : B, r i.succ (z i) *
                ∑ b : B, f (Fin.cons a (Function.update z i b)) := by
              apply Finset.sum_congr rfl
              intro a _
              simpa only [Fin.cons_succ, ← Fin.cons_update] using
                h (Fin.cons a z) i.succ
          _ = r i.succ (z i) *
                ∑ a : B, ∑ b : B, f (Fin.cons a (Function.update z i b)) := by
              rw [Finset.mul_sum]
          _ = _ := by
              dsimp only [g]
              congr 1
              exact Finset.sum_comm
      have hg : (∑ z, g z) = ∑ w, f w := by
        rw [← (Fin.consEquiv (fun _ : Fin (n+1) => B)).sum_comp f,
          Fintype.sum_prod_type]
        change (∑ z : Fin n → B, ∑ a : B, f (Fin.cons a z)) =
          ∑ a : B, ∑ z : Fin n → B, f (Fin.cons a z)
        exact Finset.sum_comm
      have ht := ih g (fun j => r j.succ) htail (Fin.tail y)
      calc
        f y = f (Fin.cons (y 0) (Fin.tail y)) := congrArg f (Fin.cons_self_tail y).symm
        _ = r 0 (y 0) * g (Fin.tail y) := hhead _ _
        _ = (∑ z, f z) * ∏ i, r i (y i) := by
          rw [ht, hg, Fin.prod_univ_succ]
          change r 0 (y 0) * ((∑ z, f z) * ∏ j : Fin n, r j.succ (y j.succ)) =
            (∑ z, f z) * (r 0 (y 0) * ∏ j : Fin n, r j.succ (y j.succ))
          ac_rfl

/-- **Memoryless channels from single-coordinate resampling.**
Fix a joint
law of input and output blocks over finite alphabets and stochastic rows
indexed by position and input letter. The joint masses factor into the input
marginal times those rows precisely when each output coordinate, conditional
on the inputs and the remaining outputs, can be resampled from the row
associated to its own input. These mass identities impose no conditions on
conditionals at null events.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Part I, Exercise I.26, p. 179. The exercise asks for the equivalence using
the single-letter conditional laws and coordinate Markov chains. The
finite-alphabet, division-free formulation with specified rows is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem memoryless_local_markov_factorization {X Y : Type*} [Finite X] [Fintype Y]
    {n : ℕ} (P : PMF ((Fin n → X) × (Fin n → Y))) (K : Fin n → X → PMF Y) :
    (∀ x y, P (x,y) = P.map Prod.fst x * ∏ i, K i (x i) (y i)) ↔
    (∀ x y i, P (x,y) =
      K i (x i) (y i) * ∑ b : Y, P (x, Function.update y i b)) := by
  classical
  constructor
  · intro h x y i
    simp_rw [h x]
    rw [← Finset.mul_sum, sum_replaced_product (fun j => K j (x j)) y i,
      ← Finset.mul_prod_erase Finset.univ (fun j => K j (x j) (y j)) (Finset.mem_univ i)]
    ac_rfl
  · intro h x y
    rw [PMF.map_fst_apply]
    exact reconstruct_from_local n (fun z => P (x,z)) (fun j b => K j (x j) b) (h x) y

end InformationTheory
