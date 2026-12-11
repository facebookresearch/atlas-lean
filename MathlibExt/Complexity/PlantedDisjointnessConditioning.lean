/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma refresh {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (t : I) (F : (I → V) → ℝ) :
    (𝔼 x : I → V, 𝔼 v : V, F (Function.update x t v)) = 𝔼 x, F x := by
  let e := Equiv.piSplitAt t (fun _ : I => V)
  have h (x : I → V) v : Function.update x t v = e.symm (v,(e x).2) := by
    funext j; by_cases eq : j=t
    · subst j; simp [e]
    · simp [e,Equiv.piSplitAt,eq]
  simp_rw [h]; rw [Fintype.expect_equiv e _ (fun p => 𝔼 v, F (e.symm (v,p.2))) (fun _ => rfl),
    ← univ_product_univ,expect_product]
  dsimp only [Prod.snd]; rw [Fintype.expect_const,expect_comm]
  rw [Fintype.expect_equiv e F (fun p => F (e.symm p)) (fun _ => by simp),
    ← univ_product_univ,expect_product]

/-- **Conditioning the planted distribution for set disjointness.**
Choose a uniformly random marked coordinate among $n>0$ positions. Off the mark, draw the
two membership bits independently across positions and uniformly from $00,01,10$. At the
mark draw a uniform pair of bits independently of everything else. The sets are disjoint
with probability $3/4$. Conditioned on disjointness, the mark remains uniform and independent
of the whole input, which now has independent uniform $00,01,10$ pairs at every position.
Otherwise the intersection consists of the mark alone. Both laws are stated as joint
expectation identities for every real statistic of the mark and input, before division by
the respective probabilities $3/4$ and $1/4$.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 6, proof of Theorem 6.13, pp. 85–87, especially the
conditioning before equation (6.3). -/
theorem planted_disjointness_conditioning {n : ℕ} [NeZero n]
    (F : Fin n → (Fin n → Bool × Bool) → ℝ) :
    let legal := fun j : Fin 3 => (decide (j=2),decide (j=1))
    let gen := fun (t : Fin n) (s : Fin n → Fin 3) (b : Bool × Bool) =>
      Function.update (fun i => legal (s i)) t b
    let dist := fun (flag : Bool) => 𝔼 t, 𝔼 s, 𝔼 b,
      if decide (∃ i, gen t s b i = (true,true)) = flag then F t (gen t s b) else 0
    dist false = (3/4)*(𝔼 t, 𝔼 s : Fin n → Fin 3, F t (fun i => legal (s i))) ∧
      dist true = (1/4)*(𝔼 t, 𝔼 s, F t (gen t s (true,true))) ∧
      (∀ t s b, ∀ i, gen t s b i = (true,true) ↔ i=t ∧ b=(true,true)) ∧
      (𝔼 t, 𝔼 s, 𝔼 b, if ∃ i, gen t s b i = (true,true) then (1:ℝ) else 0) = 1/4 := by
  classical
  intro legal gen dist
  have valid j : legal j ≠ (true,true) := by fin_cases j <;> decide
  have spec (t s b i) : gen t s b i = (true,true) ↔ i=t ∧ b=(true,true) := by
    by_cases h : i=t <;> simp [gen,h,Function.update_of_ne,valid]
  have ev t s b : (∃ i, gen t s b i = (true,true)) ↔ b=(true,true) := by simp [spec]
  have row0 t s : (𝔼 b,
      if decide (∃ i, gen t s b i = (true,true)) = false then F t (gen t s b) else 0) =
      (3/4)*(𝔼 j : Fin 3, F t (gen t s (legal j))) := by
    simp only [ev,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.sum_bool,
      Fin.sum_univ_succ,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,legal]
    norm_num; ring
  have row1 t s : (𝔼 b,
      if decide (∃ i, gen t s b i = (true,true)) = true then F t (gen t s b) else 0) =
      (1/4)*F t (gen t s (true,true)) := by
    simp only [ev,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.sum_bool,
      Fintype.card_prod,Fintype.card_bool]; norm_num; ring
  have same (t s j) : gen t s (legal j) = (fun i => legal (Function.update s t j i)) := by
    funext i; by_cases h : i=t <;> simp [gen,h,Function.update_of_ne]
  refine ⟨?_,?_,spec,?_⟩
  · dsimp only [dist]; simp_rw [row0,same, ← mul_expect]; congr 1; apply expect_congr rfl
    intro t _; exact refresh t (fun s => F t (fun i => legal (s i)))
  · dsimp only [dist]; simp_rw [row1, ← mul_expect]
  · simp_rw [ev]; have prob : (𝔼 b : Bool × Bool, if b=(true,true) then (1:ℝ) else 0)=1/4 := by
      rw [Fintype.expect_eq_sum_div_card]; simp
    simp [prob]

end MathlibExt.Computability.CommunicationComplexity
