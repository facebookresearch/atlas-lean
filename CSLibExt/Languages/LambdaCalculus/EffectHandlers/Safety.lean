/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.EffectHandlers.Substitution

/-!
# Type safety of the effect-handler calculus

Progress, preservation and safety for the fine-grain call-by-value calculus with deep handlers of
`CSLibExt.Languages.LambdaCalculus.EffectHandlers.Basic`. In a typed computation, an operation
call that no enclosing handler catches lies in the computation's effect set
(`HasCTy.mem_of_unhandled`); calls that an enclosing handler catches need not. So an answer of a
pure computation, one whose effect set is empty, is a returned value (`HasCTy.ret_of_answer`).
Steps preserve types in every context (`HasCTy.preservation`), and a closed typed computation is an
answer or steps (`HasCTy.progress`); a closed pure computation returns or steps
(`HasCTy.progress_pure`). Through the type-safety schema of `CSLibExt.Languages.TypeSafety`, every
computation reachable from a closed typed one is an answer or steps (`final_or_step`), none is
stuck (`not_stuck`), and a terminating closed pure computation returns a value of its type
(`ret_of_normal_pure`).

Answers (`Comp.Answer`) are defined without effect sets; the effect bound is the theorem
`HasCTy.mem_of_unhandled`. Progress is stated for closed computations only: under a variable in
handler position nothing steps, and such a computation is no answer.

## References

* A. Bauer and M. Pretnar, *An effect system for algebraic effects and handlers*, Logical
  Methods in Computer Science 10(4), 2014: Theorem 4.1 (Progress and Preservation) and
  Corollary 4.2 (Safety).
* M. Pretnar, *An Introduction to Algebraic Effects and Handlers*, ENTCS 319 (MFPS XXXI), 2015,
  Theorem 4.2 (Safety).
* D. Hillerström and S. Lindley, *Liberating Effects with Rows and Handlers*, TyDe 2016, §3.4:
  evaluation contexts and the handler rule (Fig. 7), and normal forms (Definition 3.2).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.EffectHandlers

universe u

variable {Op : Type u} [DecidableEq Op] {sig : Op → VTy Op × VTy Op}

/-- Typing of evaluation contexts: `ECtxTy sig Γ E C₀ C` holds when plugging a computation of type
`C₀` into `E` gives a computation of type `C` in `Γ`. -/
private inductive ECtxTy (sig : Op → VTy Op × VTy Op) :
    List (VTy Op) → ECtx Op → CTy Op → CTy Op → Prop
  /-- The hole. -/
  | hole {Γ : List (VTy Op)} {C : CTy Op} : ECtxTy sig Γ .hole C C
  /-- A `do` frame. -/
  | bindF {Γ : List (VTy Op)} {E : ECtx Op} {c₂ : Comp Op} {C₀ : CTy Op} {A B : VTy Op}
      {Δ : Finset Op} (hE : ECtxTy sig Γ E C₀ ⟨A, Δ⟩) (h₂ : HasCTy sig (A :: Γ) c₂ ⟨B, Δ⟩) :
      ECtxTy sig Γ (.bindF E c₂) C₀ ⟨B, Δ⟩
  /-- A handler frame. -/
  | handleF {Γ : List (VTy Op)} {E : ECtx Op} {cr : Comp Op} {cls : List (Op × Comp Op)}
      {C₀ : CTy Op} {A B : VTy Op} {Δ Δ' : Finset Op} (hE : ECtxTy sig Γ E C₀ ⟨A, Δ⟩)
      (hh : HasVTy sig Γ (.hdl cr cls) (.hand A Δ B Δ')) :
      ECtxTy sig Γ (.handleF cr cls E) C₀ ⟨B, Δ'⟩

/-- A typed computation in an evaluation context splits into a typed computation in the hole and
a typed context. -/
private theorem ECtxTy.of_plug :
    ∀ (E : ECtx Op) {Γ : List (VTy Op)} {c : Comp Op} {C : CTy Op},
      HasCTy sig Γ (E.plug c) C → ∃ C₀, HasCTy sig Γ c C₀ ∧ ECtxTy sig Γ E C₀ C
  | .hole, _, _, C, h => ⟨C, h, .hole⟩
  | .bindF E c₂, Γ, c, _, h => by
    change HasCTy sig Γ (.bind (E.plug c) c₂) _ at h
    cases h with
    | bind h₁ h₂ =>
      obtain ⟨C₀, hc, hE⟩ := ECtxTy.of_plug E h₁
      exact ⟨C₀, hc, .bindF hE h₂⟩
  | .handleF cr cls E, Γ, c, _, h => by
    change HasCTy sig Γ (.handle (.hdl cr cls) (E.plug c)) _ at h
    cases h with
    | handle hh hc =>
      obtain ⟨C₀, hc₀, hE⟩ := ECtxTy.of_plug E hc
      exact ⟨C₀, hc₀, .handleF hE hh⟩

/-- An operation of the hole's effect set that no handler of the context handles lies in the
context's effect set. -/
private theorem ECtxTy.mem_eff {Γ : List (VTy Op)} {E : ECtx Op} {C₀ C : CTy Op}
    (hE : ECtxTy sig Γ E C₀ C) {o : Op} (ho : o ∉ E.handled) (h₀ : o ∈ C₀.eff) : o ∈ C.eff := by
  induction hE with
  | hole => exact h₀
  | bindF _ _ ih => exact ih ho h₀
  | handleF _ hh ih =>
    have ho' : o ∉ _ ∧ o ∉ _ := not_or.mp (Finset.mem_union.not.mp ho)
    cases hh with
    | hdl _ _ hΔ => exact hΔ (Finset.mem_sdiff.mpr ⟨ih ho'.2 h₀, ho'.1⟩)

/-- **An uncaught operation lies in the effect set.** If `E[op o v]` has type `A ! Δ` in any
context and no handler of `E` handles `o`, then `o ∈ Δ`. This is an open-context analogue of the
case `ι#op ∈ ∆` of Bauer and Pretnar 2014, Theorem 4.1, which is stated for closed
computations. -/
theorem HasCTy.mem_of_unhandled {Γ : List (VTy Op)} {E : ECtx Op} {o : Op} {v : Val Op}
    {A : VTy Op} {Δ : Finset Op} (h : HasCTy sig Γ (E.plug (.op o v)) ⟨A, Δ⟩)
    (hE : o ∉ E.handled) : o ∈ Δ := by
  obtain ⟨C₀, hop, hE₀⟩ := ECtxTy.of_plug E h
  cases hop with
  | op ho _ => exact hE₀.mem_eff hE ho

/-- **Pure answers are returned values.** An answer of type `A ! ∅` in any context returns a
value: an uncaught operation call would lie in the empty effect set. -/
theorem HasCTy.ret_of_answer {Γ : List (VTy Op)} {c : Comp Op} {A : VTy Op}
    (h : HasCTy sig Γ c ⟨A, ∅⟩) (ha : c.Answer) : ∃ v, c = .ret v := by
  rcases ha with hv | ⟨E, o, v, rfl, hE⟩
  · exact hv
  · exact absurd (HasCTy.mem_of_unhandled h hE) (Finset.notMem_empty o)

/-- Plugging a computation of the hole's type into a typed context gives the context's type. -/
private theorem ECtxTy.plug {Γ : List (VTy Op)} {E : ECtx Op} {C₀ C : CTy Op}
    (hE : ECtxTy sig Γ E C₀ C) {c : Comp Op} (hc : HasCTy sig Γ c C₀) :
    HasCTy sig Γ (E.plug c) C := by
  induction hE with
  | hole => exact hc
  | bindF _ h₂ ih => exact .bind (ih hc) h₂
  | handleF _ hh ih => exact .handle hh (ih hc)

/-- Renaming keeps the typing of evaluation contexts, under the context condition of renaming. -/
private theorem ECtxTy.ren {Γ Γ' : List (VTy Op)} {E : ECtx Op} {C₀ C : CTy Op}
    (hE : ECtxTy sig Γ E C₀ C) {ρ : ℕ → ℕ} (hρ : ∀ i T, Γ[i]? = some T → Γ'[ρ i]? = some T) :
    ECtxTy sig Γ' (E.ren ρ) C₀ C := by
  induction hE with
  | hole => exact .hole
  | bindF _ h₂ ih =>
    refine .bindF ih (HasCTy.ren h₂ fun i T hi => ?_)
    cases i with
    | zero => exact hi
    | succ i => exact hρ i T hi
  | handleF _ hh ih => exact .handleF ih (HasVTy.ren hh hρ)

/-- The first clause for `o` of typed operation clauses has the clause type of `o`, whether or not
later clauses for `o` follow. -/
private theorem HasClauses.lookup {Γ : List (VTy Op)} {B : VTy Op} {Δ' : Finset Op} :
    ∀ {cls : List (Op × Comp Op)}, HasClauses sig Γ cls B Δ' → ∀ {o : Op} {c : Comp Op},
      cls.lookup o = some c → HasCTy sig (.fn (sig o).2 B Δ' :: (sig o).1 :: Γ) c ⟨B, Δ'⟩
  | [], _, _, _, h => by simp at h
  | (o', c') :: cls, hcls, o, c, h => by
    cases hcls with
    | cons hc hcls =>
      by_cases ho : o = o'
      · subst ho
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact hc
      · have hb : (o == o') = false := beq_false_of_ne ho
        have h' : cls.lookup o = some c := by
          simpa only [List.lookup_cons, hb] using h
        exact HasClauses.lookup hcls h'

/-- **Preservation.** A step preserves the type of a computation in every context. This is an
open-context analogue of preservation in Bauer and Pretnar 2014, Theorem 4.1, which is stated
for closed computations. -/
theorem HasCTy.preservation {Γ : List (VTy Op)} {c c' : Comp Op} {C : CTy Op}
    (h : HasCTy sig Γ c C) (hs : Step c c') : HasCTy sig Γ c' C := by
  induction hs generalizing C with
  | appLam =>
    cases h with
    | app hv hw =>
      cases hv with
      | lam hc => exact hc.inst hw
  | iteTrue =>
    cases h with
    | ite _ h₁ _ => exact h₁
  | iteFalse =>
    cases h with
    | ite _ _ h₂ => exact h₂
  | bindRet =>
    cases h with
    | bind h₁ h₂ =>
      cases h₁ with
      | ret hv => exact h₂.inst hv
  | handleRet =>
    cases h with
    | handle hh hc =>
      cases hh with
      | hdl hr _ _ =>
        cases hc with
        | ret hv => exact hr.inst hv
  | handleOp hlook _ =>
    cases h with
    | handle hh hc =>
      obtain ⟨C₀, hop, hE₀⟩ := ECtxTy.of_plug _ hc
      cases hop with
      | op _ hv =>
        cases hh with
        | hdl hr hcls hΔ =>
          exact (hcls.lookup hlook).inst₂ hv
            (.lam (.handle (HasVTy.ren (.hdl hr hcls hΔ) fun _ _ hi => hi)
              ((hE₀.ren (Γ' := _ :: Γ) (ρ := (· + 1)) fun _ _ hi => hi).plug
                (.ret (.var rfl)))))
  | bindCong _ ih =>
    cases h with
    | bind h₁ h₂ => exact .bind (ih h₁) h₂
  | handleCong _ ih =>
    cases h with
    | handle hh hc => exact .handle hh (ih hc)

/-- A closed value of a function type is a function. -/
private theorem HasVTy.eq_lam_of_closed {v : Val Op} {A B : VTy Op} {Δ : Finset Op}
    (h : HasVTy sig [] v (.fn A B Δ)) : ∃ c, v = .lam c := by
  cases h with
  | var hi => simp at hi
  | lam _ => exact ⟨_, rfl⟩

/-- A closed value of type `bool` is `true` or `false`. -/
private theorem HasVTy.eq_tt_or_eq_ff_of_closed {v : Val Op} (h : HasVTy sig [] v .bool) :
    v = .tt ∨ v = .ff := by
  cases h with
  | var hi => simp at hi
  | tt => exact .inl rfl
  | ff => exact .inr rfl

/-- A closed value of a handler type is a handler literal. -/
private theorem HasVTy.eq_hdl_of_closed {v : Val Op} {A B : VTy Op} {Δ Δ' : Finset Op}
    (h : HasVTy sig [] v (.hand A Δ B Δ')) : ∃ cr cls, v = .hdl cr cls := by
  cases h with
  | var hi => simp at hi
  | hdl _ _ _ => exact ⟨_, _, rfl⟩

/-- **Progress.** A closed typed computation is an answer or takes a step (Bauer and Pretnar
2014, Theorem 4.1). -/
theorem HasCTy.progress {c : Comp Op} {C : CTy Op} (h : HasCTy sig [] c C) :
    c.Answer ∨ ∃ c', Step c c' := by
  cases h with
  | ret _ => exact .inl (.inl ⟨_, rfl⟩)
  | op _ _ => exact .inl (.inr ⟨.hole, _, _, rfl, Finset.notMem_empty _⟩)
  | bind h₁ _ =>
    rcases HasCTy.progress h₁ with (⟨v, rfl⟩ | ⟨E, o, v, rfl, hE⟩) | ⟨_, hs⟩
    · exact .inr ⟨_, .bindRet⟩
    · exact .inl (.inr ⟨.bindF E _, o, v, rfl, hE⟩)
    · exact .inr ⟨_, .bindCong hs⟩
  | ite hv _ _ =>
    rcases HasVTy.eq_tt_or_eq_ff_of_closed hv with rfl | rfl
    · exact .inr ⟨_, .iteTrue⟩
    · exact .inr ⟨_, .iteFalse⟩
  | app hv _ =>
    obtain ⟨_, rfl⟩ := HasVTy.eq_lam_of_closed hv
    exact .inr ⟨_, .appLam⟩
  | handle hh hc =>
    obtain ⟨cr, cls, rfl⟩ := HasVTy.eq_hdl_of_closed hh
    rcases HasCTy.progress hc with (⟨v, rfl⟩ | ⟨E, o, v, rfl, hE⟩) | ⟨_, hs⟩
    · exact .inr ⟨_, .handleRet⟩
    · by_cases ho : o ∈ (Val.hdl cr cls).ops
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
        obtain ⟨_, hlook⟩ := Option.isSome_iff_exists.mp
          (List.lookup_isSome_iff.mpr ⟨q, hq, beq_self_eq_true q.1⟩)
        exact .inr ⟨_, .handleOp hlook hE⟩
      · exact .inl (.inr ⟨.handleF cr cls E, o, v, rfl,
          fun hmem => (Finset.mem_union.mp hmem).elim ho hE⟩)
    · exact .inr ⟨_, .handleCong hs⟩

/-- **Progress for closed pure computations.** A closed computation of type `A ! ∅` returns a
value or takes a step (Pretnar 2015, Theorem 4.2, at the empty effect set). -/
theorem HasCTy.progress_pure {c : Comp Op} {A : VTy Op} (h : HasCTy sig [] c ⟨A, ∅⟩) :
    (∃ v, c = .ret v) ∨ ∃ c', Step c c' := by
  rcases HasCTy.progress h with ha | hs
  · exact .inl (HasCTy.ret_of_answer h ha)
  · exact .inr hs

/-- **Closed typed computations reach only answers or reducible computations.** Every
computation reachable from a closed typed computation is an answer or takes a step; this is the
type-safety schema at progress and preservation. -/
theorem final_or_step {c c' : Comp Op} {C : CTy Op} (h : HasCTy sig [] c C)
    (hr : Relation.ReflTransGen Step c c') : c'.Answer ∨ ∃ c'', Step c' c'' := by
  exact TypeSafety.final_or_step_of_reflTransGen Step Comp.Answer (fun c C => HasCTy sig [] c C)
    (fun hs => HasCTy.progress hs) (fun _ _ _ hab ha => HasCTy.preservation ha hab) h hr

/-- **Closed typed computations never get stuck.** No computation reachable from a closed typed
computation is a normal form that is not an answer; this is the type-safety schema at progress
and preservation. -/
theorem not_stuck {c c' : Comp Op} {C : CTy Op} (h : HasCTy sig [] c C)
    (hr : Relation.ReflTransGen Step c c') : ¬ (¬ c'.Answer ∧ Relation.Normal Step c') := by
  exact TypeSafety.not_stuck_of_reflTransGen Step Comp.Answer (fun c C => HasCTy sig [] c C)
    (fun hs => HasCTy.progress hs) (fun _ _ _ hab ha => HasCTy.preservation ha hab) h hr

/-- **Terminating closed pure computations return a typed value.** If a closed computation of type
`A ! ∅` reaches a normal form, that normal form returns a closed value of type `A` (Bauer and
Pretnar 2014, Corollary 4.2). -/
theorem ret_of_normal_pure {c c' : Comp Op} {A : VTy Op} (h : HasCTy sig [] c ⟨A, ∅⟩)
    (hr : Relation.ReflTransGen Step c c') (hn : Relation.Normal Step c') :
    ∃ v, c' = .ret v ∧ HasVTy sig [] v A := by
  have hc' : HasCTy sig [] c' ⟨A, ∅⟩ := by
    clear hn
    induction hr with
    | refl => exact h
    | tail _ hs ih => exact ih.preservation hs
  rcases HasCTy.progress_pure hc' with ⟨v, rfl⟩ | hs
  · cases hc' with
    | ret hv => exact ⟨v, rfl, hv⟩
  · exact absurd hs hn

end Cslib.Languages.LambdaCalculus.EffectHandlers
