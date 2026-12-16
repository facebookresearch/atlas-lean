/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgram

/-!
# Compose a verified prefix with a relational stack postcondition

A consumer often needs only the result of a final test rather than its
exact terminal scratch. The checked run can be composed without imposing
any extra requirement on the scratch stacks at that exit.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

open Turing MetaMathlibExt.TM2Program

variable {K : Type} [DecidableEq K] {Γ : K → Type} {α β : Type}

/-- **Compose an exact successful prefix with a checked suffix's relational result.**

Source: derived here. -/
theorem bind_some_runs [Fintype α] {p : Partial Γ α} {q : α → Partial Γ β}
    {B C : ℕ} {S T : Stores Γ} {a : α} {post : Option β → Stores Γ → Prop}
    (h₁ : Works p B S (some (a, T))) (h₂ : (q a).Runs C T post) :
    (bind p q).Runs (B + C) S post := by
  intro L m pc ret hm v
  obtain ⟨_ | a', T', w, h, he⟩ := h₁ L m (fun i => pc (.inl i))
    (fun o => o.elim (ret none) (fun a => pc (.inr ⟨a, (q a).start⟩))) (fun l => hm (.inl l)) v
  · cases he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨b, U, w', h', hout⟩ := h₂ L m (fun i => pc (.inr ⟨_, i⟩)) ret
    (fun l => hm (.inr ⟨_, l⟩)) w
  exact ⟨b, U, w', h.trans h', hout⟩

/-- **Compose a possibly rejecting unit stage with a checked next stage.** The intermediate
store is passed according to the same option bind as its mathematical specification.

Source: derived here. -/
theorem bind_unit_option {p : Partial Γ Unit} {q : Partial Γ β}
    {A B : ℕ} {S : Stores Γ} (next : Option (Stores Γ))
    (out : Stores Γ → Option (β × Stores Γ))
    (hp : Works p A S (next.map fun T => ((), T)))
    (hq : ∀ T, next = some T → Works q B T (out T)) :
    Works (bind p (fun _ => q)) (A + B) S (next.bind out) := by
  cases h : next with
  | none =>
    have H : Works p A S none := by simpa only [h, Option.map_none] using hp
    exact (bind_none (q := fun _ : Unit => q) H).mono (Nat.le_add_right _ _)
  | some T =>
    have H : Works p A S (some ((), T)) := by simpa only [h, Option.map_some] using hp
    exact bind_some (q := fun _ : Unit => q) H (hq T h)

/-- **Convert an exact failure exit to any postcondition that permits failure.**

Source: derived here. -/
theorem runs_of_failure {p : Partial Γ β} {A : ℕ} {S : Stores Γ}
    {post : Option β → Stores Γ → Prop} (hp : Works p A S none)
    (h : ∀ T, post none T) : p.Runs A S post := by
  refine hp.weaken le_rfl ?_
  intro ans T han
  cases ans with
  | none => exact h T
  | some a => cases han

end Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial
