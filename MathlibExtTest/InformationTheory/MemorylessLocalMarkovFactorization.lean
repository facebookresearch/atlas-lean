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

namespace MathlibExtTest.MemorylessLocalMarkovFactorization

/-! The forward direction on two explicit rows. The input word is the point mass at
`x₀ = (true, false)`; each used row copies its input letter, so the output is `(true, false)`.
The rows at the null letters (`false` at position `0`, `true` at position `1`) are an arbitrary
law `q`. -/

private def x₀ : Fin 2 → Bool := ![true, false]

private noncomputable def K (q : PMF Bool) (i : Fin 2) (a : Bool) : PMF Bool :=
  if a = x₀ i then PMF.pure a else q

private noncomputable def P : PMF ((Fin 2 → Bool) × (Fin 2 → Bool)) := PMF.pure (x₀, x₀)

private theorem factor (q : PMF Bool) (x y : Fin 2 → Bool) :
    P (x, y) = P.map Prod.fst x * ∏ i, K q i (x i) (y i) := by
  classical
  simp only [P, PMF.pure_map, PMF.pure_apply, Fin.prod_univ_two]
  by_cases hx : x = x₀
  · subst hx
    have e : ((x₀, y) = (x₀, x₀)) ↔ (y 0 = true ∧ y 1 = false) := by
      constructor
      · intro h; have := congrArg Prod.snd h; subst this; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; congr 1; funext i; fin_cases i <;> simp [x₀, h0, h1]
    simp only [e]
    have k0 : K q 0 (x₀ 0) = PMF.pure true := by simp [K, x₀]
    have k1 : K q 1 (x₀ 1) = PMF.pure false := by simp [K, x₀]
    rw [k0, k1, PMF.pure_apply, PMF.pure_apply]
    cases y 0 <;> cases y 1 <;> simp
  · have : (x, y) ≠ (x₀, x₀) := fun h => hx (congrArg Prod.fst h)
    simp [this, hx]

/-- On the supported remaining output `y 1 = false`, resampling coordinate `0` gives mass one
on both sides. -/
example (q : PMF Bool) :
    P (x₀, x₀) = 1 ∧
    P (x₀, x₀) = K q 0 (x₀ 0) (x₀ 0) * ∑ b : Bool, P (x₀, Function.update x₀ 0 b) := by
  refine ⟨by simp [P], ?_⟩
  exact (InformationTheory.memoryless_local_markov_factorization P (K q)).1 (factor q) x₀ x₀ 0

/-- Outside the support: with the remaining output `y 1 = true`, the row value at coordinate
`0` is one, yet the mass and every resampled mass are zero, so the identity reads `0 = 1 * 0`. -/
example (q : PMF Bool) :
    let y : Fin 2 → Bool := ![true, true]
    K q 0 (x₀ 0) (y 0) = 1 ∧ P (x₀, y) = 0 ∧ (∑ b : Bool, P (x₀, Function.update y 0 b)) = 0 ∧
    P (x₀, y) = K q 0 (x₀ 0) (y 0) * ∑ b : Bool, P (x₀, Function.update y 0 b) := by
  intro y
  have hne (b : Bool) : (x₀, Function.update y 0 b) ≠ (x₀, x₀) := fun h => by
    have := congrFun (congrArg Prod.snd h) 1
    simp [y, x₀, Function.update_of_ne] at this
  refine ⟨by simp [K, x₀, y], ?_, ?_, ?_⟩
  · have h := hne true
    rw [show Function.update y 0 true = y by funext i; fin_cases i <;> rfl] at h
    simp [P, PMF.pure_apply, h]
  · simp [P, PMF.pure_apply, hne]
  · exact (InformationTheory.memoryless_local_markov_factorization P (K q)).1 (factor q) x₀ y 0

/-- A null input letter: for the input word `(false, false)`, which has probability zero, the
identity holds at coordinate `1` with the arbitrary row `q`, both masses being zero. -/
example (q : PMF Bool) (y : Fin 2 → Bool) :
    P (![false, false], y) =
      K q 1 false (y 1) * ∑ b : Bool, P (![false, false], Function.update y 1 b) ∧
    P (![false, false], y) = 0 := by
  refine ⟨(InformationTheory.memoryless_local_markov_factorization P (K q)).1 (factor q) _ y 1, ?_⟩
  have : (![false, false], y) ≠ (x₀, x₀) := fun h => by
    have := congrFun (congrArg Prod.fst h) 0
    simp [x₀] at this
  simp [P, PMF.pure_apply, this]

end MathlibExtTest.MemorylessLocalMarkovFactorization
