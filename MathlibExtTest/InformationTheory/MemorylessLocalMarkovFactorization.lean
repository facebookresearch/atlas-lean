/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MemorylessLocalMarkovFactorization

open scoped BigOperators ENNReal

example (r : PMF Bool) (hf : r false ≠ 0) (ht : r true ≠ 0) :
    let x : Fin 2 → Unit := fun _ => ()
    let P := r.map (fun b => (x, fun _ : Fin 2 => b))
    ¬ ∃ K : Fin 2 → Unit → PMF Bool,
      ∀ u y i, P (u,y) = K i (u i) (y i) *
        ∑ b : Bool, P (u, Function.update y i b) := by
  classical
  let x : Fin 2 → Unit := fun _ => ()
  let E : Bool → (Fin 2 → Unit) × (Fin 2 → Bool) := fun b => (x, fun _ => b)
  let P := r.map E
  change ¬ ∃ K : Fin 2 → Unit → PMF Bool, ∀ u y i, P (u,y) =
    K i (u i) (y i) * ∑ b : Bool, P (u, Function.update y i b)
  rintro ⟨K, hK⟩
  have hg := (InformationTheory.memoryless_local_markov_factorization P K).2 hK
  have hE : Function.Injective E := fun a b he =>
    congrArg (fun t : (Fin 2 → Unit) × (Fin 2 → Bool) => t.2 0) he
  have hat (b : Bool) : P (E b) = r b := by
    dsimp only [P]
    rw [PMF.map_apply, tsum_eq_single b (fun a ha => by simp [(hE.ne ha).symm])]
    simp
  let m := P.map Prod.fst x
  have diag (b : Bool) : m * (K 0 () b * K 1 () b) = r b := by
    have hh := (hg x (fun _ => b)).symm.trans (hat b)
    simpa only [m, x, Fin.prod_univ_two] using hh
  have hm : m ≠ 0 := fun hz => hf (by rw [← diag false, hz, zero_mul])
  have h₀ : K 0 () false ≠ 0 := fun hz => hf (by rw [← diag false, hz, zero_mul, mul_zero])
  have h₁ : K 1 () true ≠ 0 := fun hz => ht (by rw [← diag true, hz, mul_zero, mul_zero])
  let w : Fin 2 → Bool := ![false, true]
  have hmiss (b : Bool) : (x,w) ≠ E b := by
    intro he
    have h0 := congrArg (fun t : (Fin 2 → Unit) × (Fin 2 → Bool) => t.2 0) he
    have h1 := congrArg (fun t : (Fin 2 → Unit) × (Fin 2 → Bool) => t.2 1) he
    change false = b at h0
    change true = b at h1
    cases b <;> contradiction
  have hzero : P (x,w) = 0 := by
    dsimp only [P]
    rw [PMF.map_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (hmiss b)
  have hmix := (hg x w).symm.trans hzero
  rw [Fin.prod_univ_two] at hmix
  exact (mul_ne_zero hm (mul_ne_zero h₀ h₁)) hmix
