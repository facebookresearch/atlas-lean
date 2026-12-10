/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

/-- **Rank plus one bits suffice.** For a finite Boolean function of two inputs, deterministic
communication complexity is at most one more than the real rank of its zero-one matrix.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, Lemma 2.8 and Theorem 2.9, p. 35. -/
theorem communication_le_rank_add_one {X Y : Type*} [Fintype Y] (f : X → Y → Bool) :
    commComplexity f ≤ (commMatrix ℝ f).rank + 1 := by
  classical
  let M := commMatrix ℝ f
  let :=  Module.Finite.span_of_finite ℝ (Set.finite_range M.col)
  have ex := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.col)
  rw [← M.rank_eq_finrank_span_cols] at ex
  obtain ⟨basis,hb,span,_⟩ := ex
  choose col hc using hb
  let msg (x : X) (i : Fin M.rank) := f x (col i)
  have determines {x x' : X} (h : msg x = msg x') (y : Y) : f x y = f x' y := by
    have hy : M.col y ∈ Submodule.span ℝ (Set.range basis) := by
      rw [span]; exact Submodule.subset_span ⟨y,rfl⟩
    have realEq : M.col y x = M.col y x' := by
      generalize M.col y = z at hy ⊢
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        rw [← hc i]; exact congrArg (fun b : Bool => if b then (1 : ℝ) else 0) (congrFun h i)
      | zero => rfl
      | add _ _ _ _ e e' => exact congrArg₂ (· + ·) e e'
      | smul c _ _ e => exact congrArg (c • ·) e
    change (if f x y then (1 : ℝ) else 0) = (if f x' y then 1 else 0) at realEq
    cases e : f x y <;> cases e' : f x' y <;> simp_all
  let answer (m : Fin M.rank → Bool) (y : Y) := decide (∃ x, msg x = m ∧ f x y = true)
  let tail (m) : Protocol X Y := .bob (answer m) (.output false) (.output true)
  let p := aliceSends M.rank msg tail
  have correct : p.Computes f := by
    intro x y
    have a : answer (msg x) y = f x y := by
      apply Bool.eq_iff_iff.mpr
      simp only [answer,decide_eq_true_eq]
      exact ⟨fun ⟨w,e,hw⟩ => (determines e y).symm.trans hw, fun hx => ⟨x,rfl,hx⟩⟩
    simp [p,eval_aliceSends,tail,eval,a]
  exact (commComplexity_le_depth correct).trans (depth_aliceSends_le _ _ _ fun _ => le_rfl)

end MathlibExt.Computability.CommunicationComplexity
