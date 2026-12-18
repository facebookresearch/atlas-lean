/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Fsub.Kernel

/-!
# Kernel F-sub subtyping is decidable

A syntax-directed search decides algorithmic kernel subtyping on well-formed inputs. The search
`asubFuel` follows the rules of `Kernel.ASub`, compares the bounds of two quantifiers with the
Boolean type equality `tyBEq`, and opens both bodies at one fresh variable. It is indexed by
fuel, so it is total by construction. It is sound, and complete as soon as the fuel exceeds the
sum of the weights of the two types, where a variable weighs one more than its bound: every rule
lowers that sum, and in kernel F-sub the quantifier rule keeps the bound when it extends the
context. Hence kernel subtyping is decidable on well-formed inputs. In full F-sub, whose
quantifier rule compares bounds contravariantly, the same search need not terminate.

## References

* B. C. Pierce, *Types and Programming Languages*, MIT Press, 2002, §28.3 (the kernel F-sub
  algorithm and its termination).
* B. C. Pierce, *Programming with Intersection Types and Bounded Polymorphism*, PhD thesis,
  Carnegie Mellon University, 1991: §6.2, Example 6.2.3 (a full F-sub input on which the
  search diverges).
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Kernel

open Cslib.LambdaCalculus.LocallyNameless.Fsub Ty

variable {Var : Type*} [DecidableEq Var]

/-- **Boolean equality of types.** The structural equality test of two F-sub types, comparing
bound indices as numbers and free variables by decidable equality. -/
def tyBEq : Ty Var → Ty Var → Bool
  | .top, .top => true
  | .bvar i, .bvar j => i == j
  | .fvar X, .fvar Y => decide (X = Y)
  | .arrow σ τ, .arrow σ' τ' => tyBEq σ σ' && tyBEq τ τ'
  | .all σ τ, .all σ' τ' => tyBEq σ σ' && tyBEq τ τ'
  | .sum σ τ, .sum σ' τ' => tyBEq σ σ' && tyBEq τ τ'
  | _, _ => false

/-- **Boolean type equality decides equality.** `tyBEq σ τ` is `true` exactly when `σ = τ`. -/
theorem tyBEq_iff_eq {σ τ : Ty Var} : tyBEq σ τ = true ↔ σ = τ := by
  induction σ generalizing τ with
  | top => cases τ <;> simp [tyBEq]
  | bvar i => cases τ <;> simp [tyBEq]
  | fvar X => cases τ <;> simp [tyBEq]
  | arrow σ₁ σ₂ ih₁ ih₂ => cases τ <;> simp [tyBEq, ih₁, ih₂]
  | all σ₁ σ₂ ih₁ ih₂ => cases τ <;> simp [tyBEq, ih₁, ih₂]
  | sum σ₁ σ₂ ih₁ ih₂ => cases τ <;> simp [tyBEq, ih₁, ih₂]

/-- **Weight of a type, given the weights of its variables.** With `fw` the weight of each free
variable and `bw` the weights of the bound variables by index (`1` beyond the list): `top` weighs
`1`; an arrow or a sum one more than its two parts; and a quantifier with bound `σ` one more than
`σ` plus its body, in which the bound variable weighs one more than `σ`. -/
def tyWeight (fw : Var → ℕ) : List ℕ → Ty Var → ℕ
  | _, .top => 1
  | bw, .bvar i => bw.getD i 1
  | _, .fvar X => fw X
  | bw, .arrow σ τ => tyWeight fw bw σ + tyWeight fw bw τ + 1
  | bw, .all σ τ => tyWeight fw bw σ + tyWeight fw ((tyWeight fw bw σ + 1) :: bw) τ + 1
  | bw, .sum σ τ => tyWeight fw bw σ + tyWeight fw bw τ + 1

/-- **Weight of a variable in a context.** A type variable bound to `σ` weighs one more than the
weight of `σ` in the part of the context after its binding; a term variable, or a variable the
context does not bind, weighs `1`. -/
def varWeight : Env Var → Var → ℕ
  | [], _ => 1
  | ⟨Y, b⟩ :: Γ, X =>
    if X = Y then
      match b with
      | .sub σ => tyWeight (varWeight Γ) [] σ + 1
      | .ty _ => 1
    else varWeight Γ X

/-- **Weight of a type in a context.** The weight of `σ` when each free variable weighs its
weight in `Γ`; a variable weighs one more than its bound. -/
def weight (Γ : Env Var) (σ : Ty Var) : ℕ := tyWeight (varWeight Γ) [] σ

/-- **The kernel subtyping search with fuel.** With no fuel the search fails. Otherwise it
follows the rules of `ASub` in order: `top` on the right succeeds; a variable is a subtype of
itself, and otherwise of what its bound is a subtype of; arrows compare domains
contravariantly and codomains covariantly; sums compare covariantly; and two quantifiers
succeed when their bounds are equal by `tyBEq` and their bodies, opened at a variable fresh for
the context and both bodies and bound to that bound, are related. The type of variables `Var`
has a fresh name for every finite set. -/
def asubFuel [HasFresh Var] : ℕ → Env Var → Ty Var → Ty Var → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, σ, τ =>
    match σ, τ with
    | _, .top => true
    | .fvar X, τ =>
      (match τ with
        | .fvar Y => decide (X = Y)
        | _ => false) ||
      (match Γ.dlookup X with
        | some (.sub U) => asubFuel n Γ U τ
        | _ => false)
    | .arrow σ' τ', .arrow σ τ => asubFuel n Γ σ σ' && asubFuel n Γ τ' τ
    | .all σ' τ', .all σ τ =>
      tyBEq σ' σ &&
        (let X := HasFresh.fresh (Γ.dom ∪ τ'.fv ∪ τ.fv)
         asubFuel n (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X))
    | .sum σ' τ', .sum σ τ => asubFuel n Γ σ' σ && asubFuel n Γ τ' τ
    | _, _ => false

/-- **Weights depend only on the free variables.** If two variable weightings agree on the free
variables of `τ`, they give `τ` the same weight. -/
private theorem tyWeight_congr {fw fw' : Var → ℕ} :
    ∀ (τ : Ty Var) (bw : List ℕ), (∀ Z ∈ τ.fv, fw Z = fw' Z) →
      tyWeight fw bw τ = tyWeight fw' bw τ
  | .top, _, _ => rfl
  | .bvar _, _, _ => rfl
  | .fvar X, _, h => h X (by simp [Ty.fv])
  | .arrow σ τ, bw, h => by
    simp only [tyWeight]
    rw [tyWeight_congr σ bw (fun Z hZ => h Z (by simp [Ty.fv, hZ])),
      tyWeight_congr τ bw (fun Z hZ => h Z (by simp [Ty.fv, hZ]))]
  | .all σ τ, bw, h => by
    simp only [tyWeight]
    rw [tyWeight_congr σ bw (fun Z hZ => h Z (by simp [Ty.fv, hZ])),
      tyWeight_congr τ _ (fun Z hZ => h Z (by simp [Ty.fv, hZ]))]
  | .sum σ τ, bw, h => by
    simp only [tyWeight]
    rw [tyWeight_congr σ bw (fun Z hZ => h Z (by simp [Ty.fv, hZ])),
      tyWeight_congr τ bw (fun Z hZ => h Z (by simp [Ty.fv, hZ]))]

/-- **Binding a fresh variable keeps weights.** Pushing a binding for a variable `Y` that is not
free in `U` onto the context `Γ` leaves the weight of `U` unchanged. -/
private theorem tyWeight_varWeight_cons {Γ : Env Var} {Y : Var} {b : Binding Var} {U : Ty Var}
    (h : Y ∉ U.fv) : tyWeight (varWeight (⟨Y, b⟩ :: Γ)) [] U = tyWeight (varWeight Γ) [] U :=
  tyWeight_congr U [] (fun Z hZ => by simp [varWeight, ne_of_mem_of_not_mem hZ h])

/-- **A variable weighs one more than its bound.** In a well-formed context `Γ` that binds `X`
with bound `U`, the variable `X` weighs one more than `U`. -/
private theorem weight_fvar_of_dlookup [HasFresh Var] {Γ : Env Var} {X : Var} {U : Ty Var}
    (hΓ : Γ.Wf) (hX : Γ.dlookup X = some (Binding.sub U)) :
    weight Γ (fvar X) = weight Γ U + 1 := by
  induction Γ with
  | nil => simp at hX
  | cons b Γ ih =>
    obtain ⟨Y, bY⟩ := b
    have hΓ' : Env.Wf Γ := by cases hΓ <;> assumption
    have hYΓ : Y ∉ Context.dom Γ := by cases hΓ <;> assumption
    change varWeight (⟨Y, bY⟩ :: Γ) X = tyWeight (varWeight (⟨Y, bY⟩ :: Γ)) [] U + 1
    by_cases hXY : X = Y
    · subst hXY
      rw [List.dlookup_cons_eq] at hX
      cases hX
      have hU : Ty.Wf Γ U := by cases hΓ; assumption
      have hXU : X ∉ U.fv := Ty.Wf.nmem_fv hU hYΓ
      have hvX : varWeight (⟨X, Binding.sub U⟩ :: Γ) X = tyWeight (varWeight Γ) [] U + 1 := by
        simp [varWeight]
      rw [hvX, tyWeight_varWeight_cons hXU]
    · rw [List.dlookup_cons_ne _ (⟨Y, bY⟩ : (_ : Var) × Binding Var) hXY] at hX
      have hU : Ty.Wf Γ U := wf_of_bind_sub hΓ' hX
      have hYU : Y ∉ U.fv := Ty.Wf.nmem_fv hU hYΓ
      have hvX : varWeight (⟨Y, bY⟩ :: Γ) X = varWeight Γ X := by simp [varWeight, hXY]
      have h : varWeight Γ X = tyWeight (varWeight Γ) [] U + 1 := ih hΓ' hX
      rw [hvX, h, tyWeight_varWeight_cons hYU]

/-- **Weights of an opened type.** Opening `τ` at a variable `X` that does not occur in it, where
`X` weighs `fw' X` and every other variable as before, gives the weight of `τ` with its outermost
bound variable weighing `fw' X`. -/
private theorem tyWeight_openRec {fw fw' : Var → ℕ} {X : Var} (hfw : ∀ Z, Z ≠ X → fw' Z = fw Z) :
    ∀ (τ : Ty Var) (bw : List ℕ), X ∉ τ.fv →
      tyWeight fw' bw (Ty.openRec bw.length (fvar X) τ) = tyWeight fw (bw ++ [fw' X]) τ
  | .top, _, _ => rfl
  | .bvar i, bw, _ => by
    simp only [Ty.openRec]
    split_ifs with h
    · subst h
      simp [tyWeight]
    · simp only [tyWeight]
      rcases Nat.lt_or_gt_of_ne (Ne.symm h) with hi | hi
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · have hi' : bw.length + 1 ≤ i := hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : bw.length ≤ i),
          List.getElem?_eq_none (by simp; omega : (bw ++ [fw' X]).length ≤ i)]
  | .fvar Z, _, h => by
    simp only [Ty.openRec, tyWeight]
    exact hfw Z (fun e => h (by simp [Ty.fv, e]))
  | .arrow σ τ, bw, h => by
    simp only [Ty.openRec, tyWeight]
    rw [tyWeight_openRec hfw σ bw (fun e => h (by simp [Ty.fv, e])),
      tyWeight_openRec hfw τ bw (fun e => h (by simp [Ty.fv, e]))]
  | .all σ τ, bw, h => by
    simp only [Ty.openRec, tyWeight]
    rw [tyWeight_openRec hfw σ bw (fun e => h (by simp [Ty.fv, e]))]
    have hτ := tyWeight_openRec hfw τ ((tyWeight fw (bw ++ [fw' X]) σ + 1) :: bw)
      (fun e => h (by simp [Ty.fv, e]))
    simp only [List.length_cons, List.cons_append] at hτ
    rw [hτ]
  | .sum σ τ, bw, h => by
    simp only [Ty.openRec, tyWeight]
    rw [tyWeight_openRec hfw σ bw (fun e => h (by simp [Ty.fv, e])),
      tyWeight_openRec hfw τ bw (fun e => h (by simp [Ty.fv, e]))]

/-- **Weight of an opened body.** Opening `τ` at a variable `X` not in `τ`, in the context `Γ`
extended by `X` with bound `σ`, gives the weight of the body `τ` of a quantifier with bound `σ`
in `Γ`. -/
private theorem weight_open {Γ : Env Var} {X : Var} {σ τ : Ty Var} (hX : X ∉ τ.fv) :
    weight (⟨X, Binding.sub σ⟩ :: Γ) (τ ^ᵞ fvar X) =
      tyWeight (varWeight Γ) [weight Γ σ + 1] τ := by
  have h := tyWeight_openRec (fw := varWeight Γ) (fw' := varWeight (⟨X, Binding.sub σ⟩ :: Γ))
    (X := X) (fun Z hZ => by simp [varWeight, hZ]) τ [] hX
  have hX' : varWeight (⟨X, Binding.sub σ⟩ :: Γ) X = weight Γ σ + 1 := by simp [varWeight, weight]
  rw [hX'] at h
  simp only [List.length_nil, List.nil_append] at h
  exact h

/-- **Renaming the opening variable.** A kernel subtyping of two bodies opened at a fresh `X`
bound to `σ` holds at every other fresh `Y` bound to `σ`. -/
private theorem asub_rename_open [HasFresh Var] {Γ : Env Var} {X Y : Var} {σ τ' τ : Ty Var}
    (hX : X ∉ Γ.dom ∪ τ'.fv ∪ τ.fv) (hY : Y ∉ Γ.dom ∪ τ'.fv ∪ τ.fv)
    (h : ASub (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X)) :
    ASub (⟨Y, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar Y) (τ ^ᵞ fvar Y) := by
  by_cases hXY : X = Y
  · subst hXY
    exact h
  simp only [Finset.mem_union, not_or] at hX hY
  obtain ⟨⟨hXΓ, hXτ'⟩, hXτ⟩ := hX
  obtain ⟨⟨hYΓ, -⟩, -⟩ := hY
  have hwfX := (ASub.wf h).1
  have hΓ : Γ.Wf := by cases hwfX; assumption
  have hσ : σ.Wf Γ := by cases hwfX; assumption
  have hwfY : Env.Wf (⟨Y, Binding.sub σ⟩ :: Γ) := .sub hΓ hσ hYΓ
  have hσY : σ.Wf (⟨Y, Binding.sub σ⟩ :: Γ) := Ty.Wf.weaken_cons hσ (Env.Wf.to_ok hwfY)
  have hXdom : X ∉ Context.dom (⟨Y, Binding.sub σ⟩ :: Γ) := by
    simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert, not_or]
    exact ⟨hXY, hXΓ⟩
  have hwfXY : Env.Wf (⟨X, Binding.sub σ⟩ :: ⟨Y, Binding.sub σ⟩ :: Γ) := .sub hwfY hσY hXdom
  have h1 : ASub ([⟨X, Binding.sub σ⟩] ++ [⟨Y, Binding.sub σ⟩] ++ Γ) (τ' ^ᵞ fvar X)
      (τ ^ᵞ fvar X) := ASub.weaken (Γ := [⟨X, Binding.sub σ⟩]) h hwfXY
  have hδ : ASub (⟨Y, Binding.sub σ⟩ :: Γ) (fvar Y) σ :=
    .trans_tvar (by simp) (ASub.refl hwfY hσY)
  have h2 := ASub.map_subst (Γ := []) (X := X) (U := σ) (Δ := ⟨Y, Binding.sub σ⟩ :: Γ) h1 hδ
  rw [← open_subst_intro (fvar Y) hXτ', ← open_subst_intro (fvar Y) hXτ] at h2
  simpa using h2

/-- **Introducing a quantifier at one fresh variable.** If the bodies are related when opened at
one variable `X` fresh for `Γ` and both bodies and bound to a well-formed `σ`, the quantifiers
are related. -/
private theorem asub_all_of_fresh [HasFresh Var] {Γ : Env Var} {X : Var} {σ τ' τ : Ty Var}
    (hσ : σ.Wf Γ) (hX : X ∉ Γ.dom ∪ τ'.fv ∪ τ.fv)
    (h : ASub (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X)) :
    ASub Γ (all σ τ') (all σ τ) :=
  ASub.all (Γ.dom ∪ τ'.fv ∪ τ.fv) hσ (fun _ hY => asub_rename_open hX hY h)

/-- **Inverting a quantifier at one fresh variable.** Related quantifiers have bodies related when
opened at any variable fresh for `Γ` and both bodies. -/
private theorem asub_open_of_all [HasFresh Var] {Γ : Env Var} {X : Var} {σ τ' τ : Ty Var}
    (h : ASub Γ (all σ τ') (all σ τ)) (hX : X ∉ Γ.dom ∪ τ'.fv ∪ τ.fv) :
    ASub (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X) := by
  cases h with
  | all L _ hbody =>
    obtain ⟨Y, hY⟩ := HasFresh.fresh_exists (α := Var) (L ∪ (Γ.dom ∪ τ'.fv ∪ τ.fv))
    simp only [Finset.mem_union, not_or] at hY
    exact asub_rename_open (by simp only [Finset.mem_union, not_or]; exact hY.2) hX
      (hbody Y hY.1)

/-- **The search through a bound.** If the search with fuel `n` relates the bound `U` of `X` to
`τ`, the search with one more unit of fuel relates `X` to `τ`. -/
private theorem asubFuel_succ_fvar [HasFresh Var] {n : ℕ} {Γ : Env Var} {X : Var} {U τ : Ty Var}
    (hX : Γ.dlookup X = some (Binding.sub U)) (h : asubFuel n Γ U τ = true) :
    asubFuel (n + 1) Γ (fvar X) τ = true := by
  cases τ <;> simp [asubFuel, hX, h]

/-- **Soundness of the search.** If the search with any fuel succeeds on a well-formed context
`Γ` and types `σ` and `τ` well formed in `Γ`, then `σ` is a kernel subtype of `τ` in `Γ`. The
type of variables `Var` has a fresh name for every finite set. -/
theorem asubFuel_sound [HasFresh Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var} (hΓ : Γ.Wf)
    (hσ : σ.Wf Γ) (hτ : τ.Wf Γ) (h : asubFuel n Γ σ τ = true) : ASub Γ σ τ := by
  induction n generalizing Γ σ τ with
  | zero => simp [asubFuel] at h
  | succ n ih =>
    cases σ <;> cases τ
    all_goals simp only [asubFuel, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, false_or] at h
    any_goals exact .top hΓ hσ
    all_goals try (cases hσ; done)
    all_goals try (cases hτ; done)
    case fvar.fvar X Y =>
      rcases h with rfl | h
      · exact .refl_tvar hΓ hσ
      · split at h
        next U hU => exact .trans_tvar hU (ih hΓ (wf_of_bind_sub hΓ hU) hτ h)
        next => simp at h
    case fvar.arrow X σ₂ τ₂ | fvar.all X σ₂ τ₂ | fvar.sum X σ₂ τ₂ =>
      split at h
      next U hU => exact .trans_tvar hU (ih hΓ (wf_of_bind_sub hΓ hU) hτ h)
      next => simp at h
    case arrow.arrow σ₁ τ₁ σ₂ τ₂ =>
      cases hσ with | arrow hσ₁ hτ₁ =>
      cases hτ with | arrow hσ₂ hτ₂ =>
      exact .arrow (ih hΓ hσ₂ hσ₁ h.1) (ih hΓ hτ₁ hτ₂ h.2)
    case sum.sum σ₁ τ₁ σ₂ τ₂ =>
      cases hσ with | sum hσ₁ hτ₁ =>
      cases hτ with | sum hσ₂ hτ₂ =>
      exact .sum (ih hΓ hσ₁ hσ₂ h.1) (ih hΓ hτ₁ hτ₂ h.2)
    case all.all σ₁ τ₁ σ₂ τ₂ =>
      obtain ⟨hb, h⟩ := h
      rw [tyBEq_iff_eq] at hb
      subst hb
      have hXf := HasFresh.fresh_notMem (Context.dom Γ ∪ τ₁.fv ∪ τ₂.fv)
      generalize HasFresh.fresh (Context.dom Γ ∪ τ₁.fv ∪ τ₂.fv) = X at h hXf
      have hσ₁ : σ₁.Wf Γ := by cases hσ; assumption
      have hXΓ : X ∉ Context.dom Γ :=
        fun e => hXf (Finset.mem_union_left _ (Finset.mem_union_left _ e))
      have hwfX : Env.Wf (⟨X, Binding.sub σ₁⟩ :: Γ) := .sub hΓ hσ₁ hXΓ
      have ok := Env.Wf.to_ok hwfX
      have hvX : (fvar X).Wf (⟨X, Binding.sub σ₁⟩ :: Γ) := .var (σ := σ₁) (by simp)
      have h₁ := Ty.Wf.open_lc ok (Ty.Wf.weaken_cons hσ ok) hvX
      have h₂ := Ty.Wf.open_lc ok (Ty.Wf.weaken_cons hτ ok) hvX
      exact asub_all_of_fresh hσ₁ hXf (ih hwfX h₁ h₂ h)

/-- **Completeness of the search.** If `σ` is a kernel subtype of `τ` in `Γ` and the fuel `n`
exceeds the sum of the weights of `σ` and `τ` in `Γ`, then the search succeeds. The type of
variables `Var` has a fresh name for every finite set. -/
theorem asubFuel_complete [HasFresh Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    (h : ASub Γ σ τ) (hn : weight Γ σ + weight Γ τ < n) : asubFuel n Γ σ τ = true := by
  induction n generalizing Γ σ τ with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    cases h with
    | top hΓ hσ => cases σ <;> simp [asubFuel]
    | refl_tvar hΓ hX => simp [asubFuel]
    | trans_tvar hmem hsub =>
      have hw := weight_fvar_of_dlookup (ASub.wf hsub).1 hmem
      exact asubFuel_succ_fvar hmem (ih hsub (by omega))
    | arrow h₁ h₂ =>
      simp only [weight, tyWeight] at hn
      simp only [asubFuel, Bool.and_eq_true]
      exact ⟨ih h₁ (by simp only [weight]; omega), ih h₂ (by simp only [weight]; omega)⟩
    | sum h₁ h₂ =>
      simp only [weight, tyWeight] at hn
      simp only [asubFuel, Bool.and_eq_true]
      exact ⟨ih h₁ (by simp only [weight]; omega), ih h₂ (by simp only [weight]; omega)⟩
    | all L hσ hbody =>
      rename_i σ₀ τ₂ τ₁
      have hall := ASub.all L hσ hbody
      simp only [asubFuel, Bool.and_eq_true]
      refine ⟨tyBEq_iff_eq.mpr rfl, ?_⟩
      have hXf := HasFresh.fresh_notMem (Context.dom Γ ∪ τ₁.fv ∪ τ₂.fv)
      generalize HasFresh.fresh (Context.dom Γ ∪ τ₁.fv ∪ τ₂.fv) = X at hXf ⊢
      refine ih (asub_open_of_all hall hXf) ?_
      have hX₁ : X ∉ τ₁.fv := fun e => hXf (Finset.mem_union_left _ (Finset.mem_union_right _ e))
      have hX₂ : X ∉ τ₂.fv := fun e => hXf (Finset.mem_union_right _ e)
      rw [weight_open hX₁, weight_open hX₂]
      simp only [weight, tyWeight] at hn ⊢
      omega

/-- **The search decides kernel subtyping.** For a well-formed context `Γ` and types `σ` and `τ`
well formed in `Γ`, the search with fuel one more than the sum of their weights succeeds exactly
when `σ` is a kernel subtype of `τ`. The type of variables `Var` has a fresh name for every
finite set. -/
theorem asub_iff_asubFuel [HasFresh Var] {Γ : Env Var} {σ τ : Ty Var} (hΓ : Γ.Wf)
    (hσ : σ.Wf Γ) (hτ : τ.Wf Γ) :
    asubFuel (weight Γ σ + weight Γ τ + 1) Γ σ τ = true ↔ ASub Γ σ τ := by
  exact ⟨asubFuel_sound hΓ hσ hτ, fun h => asubFuel_complete h (Nat.lt_succ_self _)⟩

/-- **Kernel subtyping is decidable.** For a well-formed context `Γ` and types `σ` and `τ` well
formed in `Γ`, kernel subtyping of `σ` and `τ` is decided by the search with fuel one more than
the sum of their weights. The type of variables `Var` has a fresh name for every finite set. -/
def decideASub [HasFresh Var] {Γ : Env Var} {σ τ : Ty Var} (hΓ : Γ.Wf) (hσ : σ.Wf Γ)
    (hτ : τ.Wf Γ) : Decidable (ASub Γ σ τ) :=
  decidable_of_iff _ (asub_iff_asubFuel hΓ hσ hτ)

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Kernel
