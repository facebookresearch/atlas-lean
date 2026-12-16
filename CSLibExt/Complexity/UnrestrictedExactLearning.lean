/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.UniformBooleanExamples
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open Finset
open scoped BigOperators

private lemma exists_le_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) {b : ℝ}
    (h : (𝔼 a, f a) ≤ b) : ∃ a, f a ≤ b := by
  classical
  obtain ⟨a,_,ha⟩ := (univ : Finset α).exists_min_image f univ_nonempty
  exact ⟨a,(le_expect univ_nonempty ha).trans h⟩

/-- **Exact learning with unrestricted labels.** Fix any sample sequence in a finite input
domain and let $J$ be the set of distinct inputs it contains. A learner receives those
inputs and their Boolean labels. Against a uniformly random Boolean target, any deterministic
learner recovers the whole table with probability at most $2^{-|J^{\mathsf c}|}$. There is a
single learner attaining equality for every sample sequence: it keeps the observed labels and
uses a fixed label elsewhere. Consequently, for any finite uniform choice of sample sequence,
some fixed target has success probability at most the average of this bound. On $n$-bit
inputs the domain has $2^n$ points.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.33, p. 89, asks for exact learning of an arbitrary Boolean-cube
target from random examples. The optimal conditional success probability for a fixed sample
sequence and a uniformly random table on an arbitrary finite input domain is proved here. -/
theorem unrestricted_exact_recovery {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    let prob := fun (learn : (Fin m → X × Bool) → X → Bool) (s : Fin m → X) =>
      𝔼 f : X → Bool, if learn (fun i => (s i,f (s i))) = f then (1:ℝ) else 0
    let bound := fun s : Fin m → X => 1/(2:ℝ)^(univ.image s)ᶜ.card
    (∀ learn s, prob learn s ≤ bound s) ∧ (∃ learn, ∀ s, prob learn s = bound s) ∧
      ∀ {R : Type} [Fintype R] [Nonempty R] (sample : R → Fin m → X)
        (learn : R → (Fin m → X × Bool) → X → Bool),
        ∃ f : X → Bool,
          (𝔼 r, if learn r (fun i => (sample r i,f (sample r i))) = f then (1:ℝ) else 0) ≤
          𝔼 r, bound (sample r) := by
  classical
  intro prob bound
  have ratio (J : Finset X) : (2:ℝ)^J.card / Fintype.card (X → Bool) = 1/2^Jᶜ.card := by
    rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      ← card_compl_add_card J,pow_add]; field_simp
  let ok (A : (Fin m → X × Bool) → X → Bool) (s : Fin m → X) :=
    univ.filter fun f : X → Bool => A (fun i => (s i,f (s i))) = f
  have upper (A s) : prob A s ≤ bound s := by
    let J := univ.image s
    let enc (f : ↥(ok A s)) : J → Bool := fun j => f.val j.val
    have inj : Function.Injective enc := by
      intro f g h; apply Subtype.ext
      have a := (mem_filter.mp f.property).2; have b := (mem_filter.mp g.property).2
      have label (i) : f.val (s i) = g.val (s i) := congrFun h ⟨s i,mem_image_of_mem _ (mem_univ i)⟩
      rw [← a, ← b]; congr 1; funext i; rw [label i]
    have size := Fintype.card_le_of_injective enc inj
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] at size
    dsimp only [prob,bound]; rw [Fintype.expect_eq_sum_div_card,sum_boole, ← ratio J]
    apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast size
  refine ⟨upper,?_,?_⟩
  · let A (v : Fin m → X × Bool) (x : X) := if h : ∃ i, (v i).1 = x then (v h.choose).2 else false
    refine ⟨A,fun s => le_antisymm (upper A s) ?_⟩
    let J := univ.image s
    let enc (a : J → Bool) (x : X) := if h : x ∈ J then a ⟨x,h⟩ else false
    have seen (a : J → Bool) : enc a ∈ ok A s := by
      apply mem_filter.mpr ⟨mem_univ _,?_⟩; funext x; dsimp only [A]; split
      · rename_i h; exact congrArg (enc a) h.choose_spec
      · rename_i h; have out : x ∉ J := fun hx => h (by
          obtain ⟨i,_,hi⟩ := mem_image.mp hx; exact ⟨i,hi⟩)
        simp [enc,out]
    have inj : Function.Injective (fun a => (⟨enc a,seen a⟩ : ↥(ok A s))) := by
      intro a b e; funext i; have q := congrFun (congrArg Subtype.val e) i.val; simpa [enc] using q
    have le := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] at le
    dsimp only [prob,bound]; rw [Fintype.expect_eq_sum_div_card,sum_boole, ← ratio J]
    apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast le
  · intro R _ _ sample A
    have h := expect_le_expect (s := univ) (fun r _ => upper (A r) (sample r))
    dsimp only [prob] at h
    rw [expect_comm] at h
    exact exists_le_avg _ h

end Cslib.MachineLearning.PACLearning
