/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Fsub.Deterministic
public import CSLibExtTest.Languages.LambdaCalculus.LocallyNameless.Fsub.KernelDecideTests

/-!
# Tests for the deterministic fragment of full F-sub subtyping

The tests start with statement pins for every theorem and rule of
`Fsub.Deterministic` and for the signatures of the relation, the membership check and the
elaboration. The remaining tests compute by kernel reduction over natural-number variables:

- **Ghelli's input.** It is a width-0 fragment statement. Twelve elaboration steps from it are all
  defined and none reaches a statement whose right side is `⊤`; after two steps the statement has
  Ghelli's shape again (Pierce, Example 6.2.3).
- **A derivable statement.** `⊢ ∀α. ¬⊤ ≤ ∀α≤θ. ¬α` is a fragment statement with a DAllNeg-over-DTop
  derivation of height 1. Elaboration gives a statement with right side `⊤`, and elaborating that
  statement gives `none`. Full subtyping holds through conservativity, while the kernel search of
  `Fsub.KernelDecide` decides it `false` at every fuel, because the two bounds differ.
- **Exclusions.** `⊤` is never negative. Pierce's `⊢ ¬⊤ ≤ ∀α. α` is not a fragment statement,
  although full subtyping derives it. At width 1, a bound that mentions its own block's first
  variable is excluded, while the same statement with an outer bound is admitted.
- **A two-binder step.** At width 1, with distinct right bounds and right bodies naming the outer
  and the inner binder, one elaboration step gives the whole successor statement: both new
  bindings in order, the opened left side and the right side `⊤`.

Tests that go through a theorem of `Fsub.Deterministic` are proved by applying it; every other
fact is proved directly or by computation.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Deterministic

namespace DeterministicTests

open Cslib.LambdaCalculus.LocallyNameless.Fsub Ty

/-! ### Statement pins -/

/-- Pin: the signature of the membership check. -/
theorem isStmt_sig_pin {Var : Type*} :
    (isStmt (Var := Var) : ℕ → Env Var → Ty Var → Ty Var → Bool) = isStmt :=
  rfl

/-- Pin: the signature of the deterministic relation (width, context, height, left, right). -/
theorem D_sig_pin {Var : Type*} [DecidableEq Var] :
    (D (Var := Var) : ℕ → Env Var → ℕ → Ty Var → Ty Var → Prop) = D :=
  rfl

/-- Pin: the signature of the one-step elaboration. -/
theorem elabStep_sig_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] :
    (elabStep (Var := Var) : ℕ → Env Var → Ty Var → Ty Var → Option (Env Var × Ty Var × Ty Var))
      = elabStep :=
  rfl

/-- Pin: variables are negative. -/
theorem frag_var_pin {Var : Type*} {n : ℕ} (X : Var) : Frag n false (fvar X) :=
  .var X

/-- Pin: `⊤` is positive. -/
theorem frag_top_pin {Var : Type*} {n : ℕ} : Frag (Var := Var) n true top :=
  .top

/-- Pin: unbounded blocks with a positive body are negative. -/
theorem frag_neg_block_pin {Var : Type*} {n : ℕ} {σ : Ty Var} (L : Finset Var)
    (h : ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
      Frag n true (openBlock Xs σ)) :
    Frag n false (allTop (n + 1) (neg σ)) :=
  .neg_block L h

/-- Pin: bounded blocks with negative bounds and a negative body are positive. -/
theorem frag_pos_block_pin {Var : Type*} {n : ℕ} {φs : List (Ty Var)} {τ : Ty Var}
    (L : Finset Var) (hlen : φs.length = n + 1) (hφs : ∀ φ ∈ φs, Frag n false φ)
    (h : ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
      Frag n false (openBlock Xs τ)) :
    Frag n true (allBounds φs (neg τ)) :=
  .pos_block L hlen hφs h

/-- Pin: fragment membership is decidable. -/
theorem isStmt_eq_true_iff_pin {Var : Type*} [HasFresh Var] {n : ℕ} {Γ : Env Var}
    {σ τ : Ty Var} : isStmt n Γ σ τ = true ↔ IsStmt n Γ σ τ :=
  isStmt_eq_true_iff

/-- Pin: DTop. -/
theorem dtop_pin {Var : Type*} [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ : Ty Var} :
    D n Γ 0 σ top :=
  .dtop

/-- Pin: DVar. -/
theorem dvar_pin {Var : Type*} [DecidableEq Var] {n : ℕ} {Γ : Env Var} {X : Var} {B τ : Ty Var}
    {h : ℕ} (hB : Binding.sub B ∈ Γ.dlookup X) (hτ : τ ≠ top) (hd : D n Γ h B τ) :
    D n Γ (h + 1) (fvar X) τ :=
  .dvar hB hτ hd

/-- Pin: DAllNeg. -/
theorem dall_neg_pin {Var : Type*} [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    {φs : List (Ty Var)} {h : ℕ} (L : Finset Var) (hlen : φs.length = n + 1)
    (hd : ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
      D n (extendBlock Xs φs Γ) h (openBlock Xs τ) (openBlock Xs σ)) :
    D n Γ (h + 1) (allTop (n + 1) (neg σ)) (allBounds φs (neg τ)) :=
  .dall_neg L hlen hd

/-- Pin: conservativity. -/
theorem sub_iff_exists_D_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] {n : ℕ}
    {Γ : Env Var} {σ τ : Ty Var} (hs : IsStmt n Γ σ τ) (hΓ : Γ.Wf) (hσ : σ.Wf Γ)
    (hτ : τ.Wf Γ) : Sub Γ σ τ ↔ ∃ h, D n Γ h σ τ :=
  sub_iff_exists_D hs hΓ hσ hτ

/-- Pin: unique heights. -/
theorem height_unique_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] {n : ℕ} {Γ : Env Var}
    {h h' : ℕ} {σ τ : Ty Var} (hd : D n Γ h σ τ) (hd' : D n Γ h' σ τ) : h = h' :=
  hd.height_unique hd'

/-- Pin: rule exclusivity, DTop. -/
theorem top_iff_pin {Var : Type*} [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ : Ty Var} {h : ℕ} :
    D n Γ h σ top ↔ h = 0 :=
  D.top_iff

/-- Pin: rule exclusivity, DVar. -/
theorem var_iff_pin {Var : Type*} [DecidableEq Var] {n : ℕ} {Γ : Env Var} {X : Var}
    {τ : Ty Var} {h : ℕ} (hτ : τ ≠ top) :
    D n Γ h (fvar X) τ ↔ ∃ h' B, h = h' + 1 ∧ Binding.sub B ∈ Γ.dlookup X ∧ D n Γ h' B τ :=
  D.var_iff hτ

/-- Pin: rule exclusivity, DAllNeg. -/
theorem all_neg_iff_pin {Var : Type*} [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    {φs : List (Ty Var)} {h : ℕ} (hlen : φs.length = n + 1) :
    D n Γ h (allTop (n + 1) (neg σ)) (allBounds φs (neg τ)) ↔
      ∃ h', ∃ L : Finset Var, h = h' + 1 ∧ ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup →
        (∀ X ∈ Xs, X ∉ L) → D n (extendBlock Xs φs Γ) h' (openBlock Xs τ) (openBlock Xs σ) :=
  D.all_neg_iff hlen

/-- Pin: premise closure, DVar. -/
theorem var_premise_pin {Var : Type*} [DecidableEq Var] {n : ℕ} {Γ : Env Var} {X : Var}
    {B τ : Ty Var} (hs : IsStmt n Γ (fvar X) τ) (hB : Binding.sub B ∈ Γ.dlookup X) :
    IsStmt n Γ B τ :=
  hs.var_premise hB

/-- Pin: premise closure, DAllNeg. -/
theorem all_neg_premise_pin {Var : Type*} {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    {φs : List (Ty Var)} (hs : IsStmt n Γ (allTop (n + 1) (neg σ)) (allBounds φs (neg τ))) :
    ∃ L : Finset Var, ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
      IsStmt n (extendBlock Xs φs Γ) (openBlock Xs τ) (openBlock Xs σ) :=
  hs.all_neg_premise

/-- Pin: the elaboration step. -/
theorem succ_iff_elabStep_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] {n : ℕ}
    {Γ : Env Var} {σ τ : Ty Var} {h : ℕ} (hs : IsStmt n Γ σ τ) (hΓ : Γ.Wf) :
    D n Γ (h + 1) σ τ ↔ ∃ J, elabStep n Γ σ τ = some J ∧ D n J.1 h J.2.1 J.2.2 :=
  D.succ_iff_elabStep hs hΓ

/-- Pin: height zero. -/
theorem zero_iff_pin {Var : Type*} [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var} :
    D n Γ 0 σ τ ↔ τ = top :=
  D.zero_iff

/-- Pin: the algorithm. -/
theorem sub_iff_elabRun_pin {Var : Type*} [DecidableEq Var] [HasFresh Var] {n : ℕ}
    {Γ : Env Var} {σ τ : Ty Var} (hs : IsStmt n Γ σ τ) (hΓ : Γ.Wf) (hσ : σ.Wf Γ)
    (hτ : τ.Wf Γ) : Sub Γ σ τ ↔ ∃ k, elabRun n k Γ σ τ = true :=
  sub_iff_elabRun hs hΓ hσ hτ

/-! ### Ghelli's input -/

/-- Whether `k` elaboration steps from a statement are all defined. -/
def elabDefined (n : ℕ) : ℕ → Env ℕ → Ty ℕ → Ty ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, Γ, σ, τ =>
    match elabStep n Γ σ τ with
    | some J => elabDefined n k J.1 J.2.1 J.2.2
    | none => false

/-- **Ghelli's input is a width-0 fragment statement.** -/
theorem ghelli_isStmt :
    isStmt 0 Kernel.KernelTests.ghelliEnv (fvar 0) Kernel.KernelTests.ghelliRhs = true := by
  decide

/-- **Ghelli's input as a fragment statement**, through the membership theorem. -/
theorem ghelli_IsStmt :
    IsStmt 0 Kernel.KernelTests.ghelliEnv (fvar 0) Kernel.KernelTests.ghelliRhs :=
  isStmt_eq_true_iff.mp ghelli_isStmt

/-- **The regress: twelve elaboration steps are defined.** -/
theorem ghelli_elabDefined :
    elabDefined 0 12 Kernel.KernelTests.ghelliEnv (fvar 0) Kernel.KernelTests.ghelliRhs = true := by
  decide

/-- **The regress: no statement with right side `⊤` within twelve steps.** -/
theorem ghelli_elabRun :
    elabRun 0 12 Kernel.KernelTests.ghelliEnv (fvar 0) Kernel.KernelTests.ghelliRhs = false := by
  decide

/-- **The regress: two steps give Ghelli's shape again**, `α₁ ≤ ∀α₂≤α₁. ¬α₂` under
`α₁ ≤ α₀, α₀ ≤ θ`. -/
theorem ghelli_two_steps :
    (elabStep 0 Kernel.KernelTests.ghelliEnv (fvar 0) Kernel.KernelTests.ghelliRhs).bind
        (fun J => elabStep 0 J.1 J.2.1 J.2.2) =
      some (⟨1, Binding.sub (fvar 0)⟩ :: Kernel.KernelTests.ghelliEnv, fvar 1,
        all (fvar 1) (neg (bvar 0))) :=
  rfl

/-! ### A derivable statement beyond the kernel -/

/-- `∀α. ¬⊤`. -/
def lhs : Ty ℕ := allTop 1 (neg top)

/-- `∀α≤θ. ¬α`, with Ghelli's closed negative type `θ` as the bound. -/
def rhs : Ty ℕ := allBounds [Kernel.KernelTests.theta] (neg (bvar 0))

/-- **The derivable statement is a fragment statement.** -/
theorem derivable_isStmt : isStmt 0 [] lhs rhs = true := by
  decide

/-- Opening any block body `⊤` gives `⊤`. -/
theorem openBlock_top : ∀ Xs : List ℕ, openBlock Xs (top : Ty ℕ) = top
  | [] => rfl
  | _ :: Xs => openBlock_top Xs

/-- **A DAllNeg-over-DTop derivation of height 1.** -/
theorem derivable_D : D 0 [] 1 lhs rhs :=
  .dall_neg ∅ rfl (fun Xs _ _ _ => by rw [openBlock_top]; exact .dtop)

/-- **Elaboration gives a statement with right side `⊤`.** -/
theorem derivable_elabStep : (elabStep 0 [] lhs rhs).map (fun J => J.2.2) = some top :=
  rfl

/-- **Elaboration stops at that statement.** -/
theorem derivable_elabStep_dtop :
    (elabStep 0 [] lhs rhs).bind (fun J => elabStep 0 J.1 J.2.1 J.2.2) = none :=
  rfl

/-- **One elaboration step reaches `⊤`.** -/
theorem derivable_elabRun : elabRun 0 1 [] lhs rhs = true := by
  decide

/-! ### A two-binder elaboration step -/

/-- **Two binders, the outer index.** At width 1, the step from `⊢ ∀α₀α₁. ¬⊤` against
`∀α₀≤u α₁≤v. ¬α₀`, with distinct bounds `u = 0` and `v = 1`, opens both blocks at the fresh names
`2` (outer) and `3` (inner): the context gains `2 <: u` and then `3 <: v`, newest first, the new
left side is the right body opened at the outer name, and the new right side is `⊤`. The expected
statement is written out without the block helpers. -/
theorem two_binder_elabStep_outer :
    elabStep 1 [] (all top (all top (all top (bvar 0))))
        (all (fvar 0) (all (fvar 1) (all (bvar 1) (bvar 0)))) =
      some ([⟨3, Binding.sub (fvar 1)⟩, ⟨2, Binding.sub (fvar 0)⟩], fvar 2, top) :=
  rfl

/-- **Two binders, the inner index.** The same step with right body `¬α₁` gives the right body
opened at the inner name as the new left side. -/
theorem two_binder_elabStep_inner :
    elabStep 1 [] (all top (all top (all top (bvar 0))))
        (all (fvar 0) (all (fvar 1) (all (bvar 0) (bvar 0)))) =
      some ([⟨3, Binding.sub (fvar 1)⟩, ⟨2, Binding.sub (fvar 0)⟩], fvar 3, top) :=
  rfl

/-- The left side is well formed. -/
theorem lhs_wf : lhs.Wf ([] : Env ℕ) := by
  refine .all {} .top (fun X _ => ?_)
  change Ty.Wf [⟨X, Binding.sub top⟩] (all top (bvar 0))
  refine .all {X} .top (fun Y _ => ?_)
  change Ty.Wf _ (fvar Y)
  exact .var (σ := top) (by simp)

/-- The right side is well formed. -/
theorem rhs_wf : rhs.Wf ([] : Env ℕ) := by
  refine .all {} Kernel.KernelDecideTests.theta_wf (fun X _ => ?_)
  change Ty.Wf [⟨X, Binding.sub Kernel.KernelTests.theta⟩] (all (fvar X) (bvar 0))
  refine .all {X} (.var (σ := Kernel.KernelTests.theta) (by simp)) (fun Y _ => ?_)
  change Ty.Wf _ (fvar Y)
  exact .var (σ := fvar X) (by simp)

/-- **Full subtyping holds**, through conservativity. -/
theorem derivable_sub : Sub [] lhs rhs :=
  (sub_iff_exists_D (isStmt_eq_true_iff.mp derivable_isStmt) .empty lhs_wf rhs_wf).mpr
    ⟨1, derivable_D⟩

/-- **The fence: the kernel search decides the statement `false` at every fuel**, because the
bounds `⊤` and `θ` of the two quantifiers differ. The fragment lies beyond kernel F-sub. -/
theorem derivable_not_kernel (k : ℕ) : Kernel.asubFuel k ([] : Env ℕ) lhs rhs = false := by
  rcases k with _ | k <;> rfl

/-! ### Exclusions -/

/-- **E3: `⊤` is never negative**, so `⊢ ⊤ ≤ ⊤` is not a fragment statement. -/
theorem e3_not_stmt : isStmt (Var := ℕ) 0 [] top top = false := by
  decide

/-- **E5: Pierce's `⊢ ¬⊤ ≤ ∀α. α` is not a fragment statement**: both sides are
`all top (bvar 0)`, which is neither negative nor positive. -/
theorem e5_not_stmt : isStmt (Var := ℕ) 0 [] (neg top) (all top (bvar 0)) = false := by
  decide

/-- **E5: full subtyping derives `⊢ ¬⊤ ≤ ∀α. α`**, by reflexivity. -/
theorem e5_sub : Sub ([] : Env ℕ) (neg top) (all top (bvar 0)) := by
  refine Sub.refl .empty (.all {} .top (fun X _ => ?_))
  change Ty.Wf _ (fvar X)
  exact .var (σ := top) (by simp)

/-- **E6: at width 1, a bound that mentions its own block's first variable is excluded.** -/
theorem e6_not_stmt :
    isStmt (Var := ℕ) 1 [] (allTop 2 (neg top)) (allBounds [fvar 7, bvar 0] (neg (bvar 1))) =
      false := by
  decide

/-- **E6, contrast: the same statement with an outer bound is admitted.** -/
theorem e6_outer_bound :
    isStmt (Var := ℕ) 1 [⟨7, Binding.sub (fvar 8)⟩] (allTop 2 (neg top))
      (allBounds [fvar 7, fvar 7] (neg (bvar 1))) = true := by
  decide

end DeterministicTests

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Deterministic
