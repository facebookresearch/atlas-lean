/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Fsub.Kernel

/-!
# Tests for kernel F-sub subtyping

Statement pins for every constructor and theorem of `Fsub.Kernel`; a kernel derivation of
`∀X<:⊤. X → X <: ∀X<:⊤. X → ⊤` and its image in full F-sub; the rejection of
`∀X<:⊤. X → X <: ∀X<:⊤. ⊤ → X`; a judgment that full F-sub derives and kernel F-sub rejects,
since the bounds differ; and the rejection of Ghelli's input, on which the full F-sub search
diverges. Tests that go through a statement of `Fsub.Kernel` are proved by applying that
statement; every other fact is proved directly. Variables are natural numbers.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Kernel

namespace KernelTests

open Cslib.LambdaCalculus.LocallyNameless.Fsub Ty

/-! ### Statement pins: the rules -/

/-- **Pin: the algorithmic `top` rule.** -/
theorem asub_top_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ : Ty Var}, Γ.Wf → σ.Wf Γ → ASub Γ σ top :=
  @ASub.top Var _

/-- **Pin: the algorithmic reflexivity rule for variables.** -/
theorem asub_refl_tvar_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {X : Var}, Γ.Wf → (fvar X).Wf Γ → ASub Γ (fvar X) (fvar X) :=
  @ASub.refl_tvar Var _

/-- **Pin: the algorithmic bound rule for variables.** -/
theorem asub_trans_tvar_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {X : Var} {σ σ' : Ty Var},
      Binding.sub σ ∈ Γ.dlookup X → ASub Γ σ σ' → ASub Γ (fvar X) σ' :=
  @ASub.trans_tvar Var _

/-- **Pin: the algorithmic arrow rule.** -/
theorem asub_arrow_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ σ' τ τ' : Ty Var},
      ASub Γ σ σ' → ASub Γ τ' τ → ASub Γ (arrow σ' τ') (arrow σ τ) :=
  @ASub.arrow Var _

/-- **Pin: the kernel quantifier rule.** -/
theorem asub_all_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ τ τ' : Ty Var} (L : Finset Var), σ.Wf Γ →
      (∀ X ∉ L, ASub (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X)) →
      ASub Γ (all σ τ') (all σ τ) :=
  @ASub.all Var _

/-- **Pin: the algorithmic sum rule.** -/
theorem asub_sum_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ σ' τ τ' : Ty Var},
      ASub Γ σ' σ → ASub Γ τ' τ → ASub Γ (sum σ' τ') (sum σ τ) :=
  @ASub.sum Var _

/-- **Pin: declarative reflexivity.** -/
theorem dsub_refl_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ : Ty Var}, Γ.Wf → σ.Wf Γ → DSub Γ σ σ :=
  @DSub.refl Var _

/-- **Pin: declarative transitivity.** -/
theorem dsub_trans_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ δ τ : Ty Var}, DSub Γ σ δ → DSub Γ δ τ → DSub Γ σ τ :=
  @DSub.trans Var _

/-- **Pin: the declarative `top` rule.** -/
theorem dsub_top_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ : Ty Var}, Γ.Wf → σ.Wf Γ → DSub Γ σ top :=
  @DSub.top Var _

/-- **Pin: the declarative variable rule.** -/
theorem dsub_tvar_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {X : Var} {σ : Ty Var},
      Γ.Wf → Binding.sub σ ∈ Γ.dlookup X → DSub Γ (fvar X) σ :=
  @DSub.tvar Var _

/-- **Pin: the declarative arrow rule.** -/
theorem dsub_arrow_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ σ' τ τ' : Ty Var},
      DSub Γ σ σ' → DSub Γ τ' τ → DSub Γ (arrow σ' τ') (arrow σ τ) :=
  @DSub.arrow Var _

/-- **Pin: the declarative kernel quantifier rule.** -/
theorem dsub_all_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ τ τ' : Ty Var} (L : Finset Var), σ.Wf Γ →
      (∀ X ∉ L, DSub (⟨X, Binding.sub σ⟩ :: Γ) (τ' ^ᵞ fvar X) (τ ^ᵞ fvar X)) →
      DSub Γ (all σ τ') (all σ τ) :=
  @DSub.all Var _

/-- **Pin: the declarative sum rule.** -/
theorem dsub_sum_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ σ' τ τ' : Ty Var},
      DSub Γ σ' σ → DSub Γ τ' τ → DSub Γ (sum σ' τ') (sum σ τ) :=
  @DSub.sum Var _

/-! ### Statement pins: the theorems -/

/-- **Pin: bounds in a well-formed context are well formed.** -/
theorem wf_of_bind_sub_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {X : Var} {σ : Ty Var}, Γ.Wf → Binding.sub σ ∈ Γ.dlookup X → σ.Wf Γ :=
  @wf_of_bind_sub Var _

/-- **Pin: kernel subtypes are well formed.** -/
theorem asub_wf_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {Γ : Env Var} {σ τ : Ty Var}, ASub Γ σ τ → Γ.Wf ∧ σ.Wf Γ ∧ τ.Wf Γ :=
  @ASub.wf Var _ _

/-- **Pin: reflexivity.** -/
theorem asub_refl_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ : Env Var} {σ : Ty Var}, Γ.Wf → σ.Wf Γ → ASub Γ σ σ :=
  @ASub.refl Var _

/-- **Pin: weakening.** -/
theorem asub_weaken_pin {Var : Type*} [DecidableEq Var] :
    ∀ {Γ Δ Θ : Env Var} {σ τ : Ty Var}, ASub (Γ ++ Θ) σ τ → (Γ ++ Δ ++ Θ).Wf →
      ASub (Γ ++ Δ ++ Θ) σ τ :=
  @ASub.weaken Var _

/-- **Pin: transitivity.** -/
theorem asub_trans_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {Γ : Env Var} {σ δ τ : Ty Var}, ASub Γ σ δ → ASub Γ δ τ → ASub Γ σ τ :=
  @ASub.trans Var _ _

/-- **Pin: type substitution.** -/
theorem asub_map_subst_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {Γ Δ : Env Var} {X : Var} {σ τ δ U : Ty Var},
      ASub (Γ ++ ⟨X, Binding.sub U⟩ :: Δ) σ τ → ASub Δ δ U →
        ASub (Γ.mapVal (·[X := δ]) ++ Δ) (σ[X := δ]) (τ[X := δ]) :=
  @ASub.map_subst Var _ _

/-- **Pin: declarative subtypes are well formed.** -/
theorem dsub_wf_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {Γ : Env Var} {σ τ : Ty Var}, DSub Γ σ τ → Γ.Wf ∧ σ.Wf Γ ∧ τ.Wf Γ :=
  @DSub.wf Var _ _

/-- **Pin: transitivity elimination.** -/
theorem asub_iff_dsub_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {Γ : Env Var} {σ τ : Ty Var}, ASub Γ σ τ ↔ DSub Γ σ τ :=
  @asub_iff_dsub Var _ _

/-- **Pin: kernel subtyping is full subtyping.** -/
theorem asub_toSub_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    ∀ {Γ : Env Var} {σ τ : Ty Var}, ASub Γ σ τ → Sub Γ σ τ :=
  @ASub.toSub Var _ _

/-! ### Examples -/

/-- **A kernel subtype.** `∀X<:⊤. X → X` is a kernel subtype of `∀X<:⊤. X → ⊤`. -/
theorem kernel_example :
    ASub ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0))) (all top (arrow (bvar 0) top)) := by
  refine ASub.all {} .top (fun X _ => ?_)
  have hΓ : Env.Wf ([⟨X, Binding.sub top⟩] : Env ℕ) := .sub .empty .top (by simp)
  have hX : (fvar X).Wf ([⟨X, Binding.sub top⟩] : Env ℕ) := .var (σ := top) (by simp)
  exact .arrow (.refl_tvar hΓ hX) (.top hΓ hX)

/-- **Its image in full F-sub.** `∀X<:⊤. X → X` is a subtype of `∀X<:⊤. X → ⊤` in full F-sub. -/
theorem kernel_example_full :
    Sub ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0))) (all top (arrow (bvar 0) top)) :=
  kernel_example.toSub

/-- **A kernel rejection.** `∀X<:⊤. X → X` is not a kernel subtype of `∀X<:⊤. ⊤ → X`: the
domains would need `⊤` below the variable. -/
theorem kernel_rejection :
    ¬ ASub ([] : Env ℕ) (all top (arrow (bvar 0) (bvar 0))) (all top (arrow top (bvar 0))) := by
  intro h
  cases h with
  | all L _ hbody =>
    obtain ⟨X, hX⟩ := HasFresh.fresh_exists (α := ℕ) L
    have h' := hbody X hX
    simp only [Ty.open', Ty.openRec] at h'
    cases h' with
    | arrow h₁ _ => cases h₁

/-- **Full F-sub derives what kernel F-sub rejects.** `∀X<:⊤. ⊤` is a subtype of
`∀X<:⊤ → ⊤. ⊤` in full F-sub, whose quantifier rule compares bounds contravariantly, but not a
kernel subtype, since the bounds differ. -/
theorem full_not_kernel :
    Sub ([] : Env ℕ) (all top top) (all (arrow top top) top) ∧
      ¬ ASub ([] : Env ℕ) (all top top) (all (arrow top top) top) := by
  refine ⟨?_, fun h => by cases h⟩
  refine Sub.all {} (.top .empty (.arrow .top .top)) (fun X _ => ?_)
  exact .top (.sub .empty (.arrow .top .top) (by simp)) .top

/-- **Negation.** `¬τ := ∀α<:τ. α`. -/
def neg (τ : Ty ℕ) : Ty ℕ := all τ (bvar 0)

/-- **Ghelli's bound.** `θ := ∀α<:⊤. ¬(∀β<:α. ¬β)`. -/
def theta : Ty ℕ := all top (neg (all (bvar 0) (neg (bvar 0))))

/-- **Ghelli's context.** The variable `0` bound to `θ`. -/
def ghelliEnv : Env ℕ := [⟨0, Binding.sub theta⟩]

/-- **Ghelli's right-hand side.** `∀α₁<:α₀. ¬α₁`, with `α₀` the variable `0`. -/
def ghelliRhs : Ty ℕ := all (fvar 0) (neg (bvar 0))

/-- **Ghelli's input is rejected.** In the context `α₀<:θ`, the variable `α₀` is not a kernel
subtype of `∀α₁<:α₀. ¬α₁`: its bound `θ` quantifies over `⊤`, not over `α₀`. -/
theorem ghelli_not_asub : ¬ ASub ghelliEnv (fvar 0) ghelliRhs := by
  intro h
  cases h with
  | trans_tvar hmem hsub =>
    simp [ghelliEnv, theta] at hmem
    subst hmem
    cases hsub

end KernelTests

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Kernel
