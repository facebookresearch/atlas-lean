/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Comp.lean` (`JoshuaTan42/millennium-cook-levin`, commit
`879c4835640119ad009abeb62ebd7a96f87eb9e8`), through its ports in this repository,
`MathlibExt/Computability/TuringMachine/Composition.lean` and
`MathlibExt/Computability/TuringMachine/Iteration.lean`:
Copyright 2026 Joshua Tan.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joshua Tan (original development); ported by Adam Kiezun and Metamate.
Adapted portions: `iter_run_gen` follows `iter_run`, `compOutputsOn` follows `compOutputs`, and
`iterFromComputable` follows `iterComputable`, each with the iterated machine started from the
output of a first machine and with the lengths bounded along the orbit only. The bound
`iterFromTime` is new.
-/

module

public import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Iteration with a length bound along the orbit

`IsPolyTime.iterate` needs every application of the step to lengthen the encoding by a constant.
Here the bound is only required along the orbit of the initial state `init a`: if every iterate
`f^[i] (init a)` for `i ≤ |e (init a)| + 1` has encoding of length at most `P (|e (init a)|)`, then
`a ↦ f^[|e (init a)| + 1] (init a)` is polynomial-time.
-/

@[expose] public section

namespace MetaMathlibExt.TM2Iteration

open Turing StateTransition Function TM2Composition

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section main

variable {β βΓ : Type} {eβ : β → List βΓ} {f : β → β} (h : TM2ComputableInPolyTime eβ eβ f)

/-- The iterated machine runs within `4 N + 2 + (N + 1) (T(L) + 4 L + 3)` steps when every iterate
has encoding of length at most `L`. -/
theorem iter_run_gen (L : ℕ) (b : β)
    (hL : ∀ i ≤ (eβ b).length + 1, (eβ (f^[i] b)).length ≤ L) :
    ∃ s ≤ 4 * (eβ b).length + 2 + ((eβ b).length + 1) * (h.time.eval L + 4 * L + 3),
      (flip bind (iterTM h.tm (glue h h)).step)^[s]
          (some (initList (iterTM h.tm (glue h h)) (inp h b))) =
        some (haltList (iterTM h.tm (glue h h)) (out h (f^[(eβ b).length + 1] b))) := by
  set N := (eβ b).length with hNdef
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N]
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s', hs', P₃⟩ := run_loop h L N b ((inp h b).reverse ++ []) (by simp [hN]) hL
  refine ⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) + (2 * (inp h b).length + 1), ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
    omega
  · rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃

end main

end MetaMathlibExt.TM2Iteration

namespace MetaMathlibExt.TM2Composition

open Turing StateTransition Function

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section main

variable {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
  {f : α → β}

/-- Composition with a second machine that only has to run on the image of the first. -/
theorem compOutputsOn (h₁ : TM2ComputableInPolyTime eα eβ f) (M₂ : FinTM2)
    (iA : M₂.Γ M₂.k₀ ≃ βΓ) (oA : M₂.Γ M₂.k₁ ≃ γΓ) (T₂ : Polynomial ℕ) (g : β → γ)
    (hrun : ∀ a, ∃ s ≤ T₂.eval (eβ (f a)).length,
      (flip bind M₂.step)^[s] (some (initList M₂ (List.map iA.invFun (eβ (f a))))) =
        some (haltList M₂ (List.map oA.invFun (eγ (g (f a))))))
    (a : α) :
    Nonempty (TM2OutputsInTime (compTM h₁.tm M₂ (fun y => iA.symm (h₁.outputAlphabet y)))
      (List.map h₁.inputAlphabet.invFun (eα a))
      (some (List.map oA.invFun (eγ (g (f a)))))
      ((h₁.time + Polynomial.C 4 * midPoly h₁ + Polynomial.C 2 +
        T₂.comp (midPoly h₁)).eval (eα a).length)) := by
  let φ : h₁.tm.Γ h₁.tm.k₁ → X M₂ := fun y => iA.symm (h₁.outputAlphabet y)
  let inp := List.map h₁.inputAlphabet.invFun (eα a)
  let L := List.map h₁.outputAlphabet.invFun (eβ (f a))
  let inp₂ := List.map iA.invFun (eβ (f a))
  let out := List.map oA.invFun (eγ (g (f a)))
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := h₁.outputsFun a
  obtain ⟨s₂, hs₂, e₂⟩ := hrun a
  change (flip bind h₁.tm.step)^[s₁] (some (initList h₁.tm inp)) =
      some (haltList h₁.tm L) at e₁
  change (flip bind M₂.step)^[s₂] (some (initList M₂ inp₂)) =
      some (haltList M₂ out) at e₂
  have P₁ : (flip bind (TM2.step (prog h₁.tm M₂ φ)))^[s₁]
      (some (emb₁ (M₂ := M₂) (initList h₁.tm inp))) =
      some (emb₁ (M₂ := M₂) (haltList h₁.tm L)) :=
    iter_sim (emb₁ (M₂ := M₂)) (fun _ _ h => step_emb₁ φ h) _ _ _ e₁
  have P₂ : (flip bind (TM2.step (prog h₁.tm M₂ φ)))^[2 * L.length + 1]
      (some (emb₁ (M₂ := M₂) (haltList h₁.tm L))) =
      some ⟨some (pop2 h₁.tm M₂), (h₁.tm.initialState, M₂.initialState, none),
        mkStk h₁.tm M₂ (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩ :=
    copy₁ φ L _ _ _ _ _ _ (haltList_stk_self _ _)
  have hT : ((L.map φ).reverse ++ []).reverse ++ [] = inp₂ := by
    simp [L, inp₂, φ, List.map_map, Function.comp_def]
  have P₃ : (flip bind (TM2.step (prog h₁.tm M₂ φ)))^[2 * ((L.map φ).reverse ++ []).length + 1]
      (some ⟨some (pop2 h₁.tm M₂), (h₁.tm.initialState, M₂.initialState, none),
        mkStk h₁.tm M₂ (update (haltList h₁.tm L).stk h₁.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩) =
      some (emb₂ (M₁ := h₁.tm) (initList M₂ inp₂)) := by
    rw [copy₂, update_haltList_stk]
    rw [hT, update_nil_eq_initList]
    rfl
  have P₄ : (flip bind (TM2.step (prog h₁.tm M₂ φ)))^[s₂]
      (some (emb₂ (M₁ := h₁.tm) (initList M₂ inp₂))) =
      some (emb₂ (M₁ := h₁.tm) (haltList M₂ out)) :=
    iter_sim (emb₂ (M₁ := h₁.tm)) (fun _ _ h => step_emb₂ φ h) _ _ _ e₂
  refine ⟨⟨⟨s₂ + (2 * ((L.map φ).reverse ++ []).length + 1) + (2 * L.length + 1) + s₁, ?_⟩, ?_⟩⟩
  · change (flip bind (compTM h₁.tm M₂ φ).step)^[_]
        (some (initList (compTM h₁.tm M₂ φ) inp)) =
      Option.map (haltList (compTM h₁.tm M₂ φ)) (some out)
    rw [initList_compTM]; simp only [Option.map]; rw [haltList_compTM]
    change (flip bind (TM2.step (prog h₁.tm M₂ φ)))^[_] _ = _
    erw [iterate_add_apply, iterate_add_apply, iterate_add_apply]
    erw [P₁, P₂, P₃, P₄]
    rfl
  · change s₁ ≤ h₁.time.eval (eα a).length at hs₁
    have hlen := length_iter h₁.tm h₁.tm.k₁ _ _ _ e₁
    rw [haltList_stk_self] at hlen
    have hinit := initList_stk_length_le h₁.tm inp h₁.tm.k₁
    have hL : L.length = (eβ (f a)).length := by simp [L]
    have hinp : inp.length = (eα a).length := by simp [inp]
    have hm : (eβ (f a)).length ≤
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      have := Nat.mul_le_mul_left (pushBound h₁.tm) hs₁
      omega
    have hp₂ := eval_mono T₂ hm
    have hmid : (midPoly h₁).eval (eα a).length =
        (eα a).length + pushBound h₁.tm * h₁.time.eval (eα a).length := by
      simp [midPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hmid]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero, hL]
    omega

end main

end MetaMathlibExt.TM2Composition

namespace MetaMathlibExt.TM2Iteration

open Turing StateTransition Function TM2Composition

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section from_init

variable {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {init : α → β} {f : β → β}

/-- The time bound of the iterated machine on states of length `N` whose iterates have length at
most `P N`. -/
noncomputable def iterFromTime (h : TM2ComputableInPolyTime eβ eβ f) (P : Polynomial ℕ) :
    Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp P + Polynomial.C 4 * P + Polynomial.C 3)

/-- The polynomial-time computation of `a ↦ f^[|e (init a)| + 1] (init a)`. -/
noncomputable def iterFromComputable (h₀ : TM2ComputableInPolyTime eα eβ init)
    (h : TM2ComputableInPolyTime eβ eβ f) (P : Polynomial ℕ)
    (hP : ∀ a, ∀ i ≤ (eβ (init a)).length + 1,
      (eβ (f^[i] (init a))).length ≤ P.eval (eβ (init a)).length) :
    TM2ComputableInPolyTime eα eβ (fun a => f^[(eβ (init a)).length + 1] (init a)) where
  tm := compTM h₀.tm (iterTM h.tm (glue h h)) (glue h₀ h)
  inputAlphabet := h₀.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h₀.time + Polynomial.C 4 * midPoly h₀ + Polynomial.C 2 +
    (iterFromTime h P).comp (midPoly h₀)
  outputsFun a := Classical.choice
    (compOutputsOn h₀ (iterTM h.tm (glue h h)) h.inputAlphabet h.outputAlphabet
      (iterFromTime h P) (fun b => f^[(eβ b).length + 1] b)
      (fun a => by
        obtain ⟨s, hs, e⟩ := iter_run_gen h (P.eval (eβ (init a)).length) (init a) (hP a)
        refine ⟨s, ?_, e⟩
        simp only [iterFromTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
        exact hs) a)

end from_init

end MetaMathlibExt.TM2Iteration

namespace MetaMathlibExt.ComplexityTheory

open BitstringEncoding

/-- **Iteration from an initial state, with a bound along the orbit.** If `init` and `f` are
polynomial-time and the iterates `f^[i] (init a)`, `i ≤ |e (init a)| + 1`, have encodings of length
at most `P (|e (init a)|)`, then `a ↦ f^[|e (init a)| + 1] (init a)` is polynomial-time. -/
theorem IsPolyTime.iterate_from {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {init : α → β} (hinit : IsPolyTime init) {f : β → β} (hf : IsPolyTime f) (P : Polynomial ℕ)
    (hP : ∀ a, ∀ i ≤ (bitEncode (init a)).length + 1,
      (bitEncode (f^[i] (init a))).length ≤ P.eval (bitEncode (init a)).length) :
    IsPolyTime (fun a => f^[(bitEncode (init a)).length + 1] (init a)) := by
  obtain ⟨h₀⟩ := hinit
  obtain ⟨h⟩ := hf
  exact ⟨TM2Iteration.iterFromComputable h₀ h P hP⟩

end MetaMathlibExt.ComplexityTheory
