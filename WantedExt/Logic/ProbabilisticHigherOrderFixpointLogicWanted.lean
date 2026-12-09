/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import CSLibExt.Logics.Modal.MuCalculus
public import Mathlib.Topology.UnitInterval

@[expose] public section

namespace MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted

inductive Ty where
  | prop
  | arrow : Ty → Ty → Ty
  deriving DecidableEq

def Ty.order : Ty → ℕ
  | .prop => 0
  | .arrow σ τ => max (σ.order + 1) τ.order

/-- Nontrivial rational bounds: `> r` with `0 ≤ r < 1`, or `≥ r` with `0 < r ≤ 1`. -/
inductive Threshold where
  | gt (r : ℚ) (nonneg : 0 ≤ r) (lt_one : r < 1)
  | ge (r : ℚ) (pos : 0 < r) (le_one : r ≤ 1)

def Threshold.holds (J : Threshold) (x : unitInterval) : Prop :=
  match J with
  | .gt r _ _ => (r : ℝ) < (x : ℝ)
  | .ge r _ _ => (r : ℝ) ≤ (x : ℝ)

/-- De Bruijn variables whose types are recorded in their context. -/
inductive TypedVar : List Ty → Ty → Type where
  | zero {Γ : List Ty} {τ : Ty} : TypedVar (τ :: Γ) τ
  | succ {Γ : List Ty} {σ τ : Ty} : TypedVar Γ τ → TypedVar (σ :: Γ) τ

/-- PHFL syntax indexed by its typing context and result type. -/
inductive Formula (AP : Type) : List Ty → Ty → Type where
  | atom {Γ : List Ty} : AP → Formula AP Γ .prop
  | var {Γ : List Ty} {τ : Ty} : TypedVar Γ τ → Formula AP Γ τ
  | disj {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop → Formula AP Γ .prop
  | conj {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop → Formula AP Γ .prop
  | threshold {Γ : List Ty} : Formula AP Γ .prop → Threshold → Formula AP Γ .prop
  | box {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop
  | diamond {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop
  | next {Γ : List Ty} : Formula AP Γ .prop → Formula AP Γ .prop
  | mu {Γ : List Ty} {τ : Ty} : Formula AP (τ :: Γ) τ → Formula AP Γ τ
  | nu {Γ : List Ty} {τ : Ty} : Formula AP (τ :: Γ) τ → Formula AP Γ τ
  | lam {Γ : List Ty} {σ τ : Ty} : Formula AP (σ :: Γ) τ → Formula AP Γ (.arrow σ τ)
  | app {Γ : List Ty} {σ τ : Ty} :
      Formula AP Γ (.arrow σ τ) → Formula AP Γ σ → Formula AP Γ τ

def Formula.subtermOrder {AP : Type} {Γ : List Ty} {τ : Ty}
    (φ : Formula AP Γ τ) : ℕ :=
  max τ.order <| match φ with
    | .atom _ => 0
    | .var _ => 0
    | .disj φ ψ => max φ.subtermOrder ψ.subtermOrder
    | .conj φ ψ => max φ.subtermOrder ψ.subtermOrder
    | .threshold φ _ => φ.subtermOrder
    | .box φ => φ.subtermOrder
    | .diamond φ => φ.subtermOrder
    | .next φ => φ.subtermOrder
    | .mu φ => φ.subtermOrder
    | .nu φ => φ.subtermOrder
    | .lam φ => φ.subtermOrder
    | .app φ ψ => max φ.subtermOrder ψ.subtermOrder

/-- The largest type order in the typing derivation, including the context. -/
def Formula.order {AP : Type} {Γ : List Ty} {τ : Ty} (φ : Formula AP Γ τ) : ℕ :=
  max (Γ.foldr (fun σ n => max σ.order n) 0) φ.subtermOrder

/-- The order-zero fragment of PHFL, the probabilistic `μᵖ`-calculus. -/
def MuPFormula (AP : Type) (Γ : List Ty) : Type :=
  {φ : Formula AP Γ .prop // φ.order = 0}

/-- Quantitative predicates at ground type, and monotone functions at arrow types. -/
noncomputable def typeDomain (S : Type) : Ty → Σ α : Type, CompleteLattice α
  | .prop => ⟨S → unitInterval, inferInstance⟩
  | .arrow σ τ =>
      let A := typeDomain S σ
      let B := typeDomain S τ
      letI : CompleteLattice A.1 := A.2
      letI : CompleteLattice B.1 := B.2
      ⟨A.1 →o B.1, inferInstance⟩

abbrev Domain (S : Type) (τ : Ty) : Type := (typeDomain S τ).1

noncomputable instance (S : Type) (τ : Ty) : CompleteLattice (Domain S τ) :=
  (typeDomain S τ).2

abbrev Environment (S : Type) (Γ : List Ty) : Type :=
  ∀ τ, TypedVar Γ τ → Domain S τ

def extendEnvironment {S : Type} {Γ : List Ty} {τ : Ty}
    (η : Environment S Γ) (x : Domain S τ) : Environment S (τ :: Γ) :=
  fun _ v => match v with
    | .zero => x
    | .succ w => η _ w

noncomputable def extendHom {S : Type} {Γ : List Ty} {τ : Ty}
    (η : Environment S Γ) : Domain S τ →o Environment S (τ :: Γ) where
  toFun := extendEnvironment η
  monotone' := by
    intro x y h σ v
    cases v with
    | zero => exact h
    | succ w => exact le_rfl

def emptyEnvironment (S : Type) : Environment S [] := fun _ v => nomatch v

noncomputable def indicator (P : Prop) : unitInterval := by
  classical
  exact if P then 1 else 0

/-- A semantics of PHFL formulas over the Markov chain `M`: `eval` sends a formula of type `τ`
in context `Γ` to a map from environments to the domain of `τ`, monotone in the environment,
such that atoms are the indicators of their labels, variables read the environment, disjunction
and conjunction are pointwise maximum and minimum, `[φ]_J` is the indicator of `J`, `□` and `♦`
are the minimum and maximum over successors, `○` is the transition-weighted sum, `μ` and `ν` are
least and greatest fixpoints, and `λ` and application are abstraction and application. -/
structure Semantics {S AP : Type} [Fintype S] (M : Cslib.Probabilistic.DTMC S AP) where
  eval : {Γ : List Ty} → {τ : Ty} → Formula AP Γ τ → (Environment S Γ →o Domain S τ)
  atom_eq : ∀ {Γ : List Ty} (p : AP) (η : Environment S Γ) (s : S),
    eval (.atom p) η s = indicator (p ∈ M.label s)
  var_eq : ∀ {Γ : List Ty} {τ : Ty} (v : TypedVar Γ τ) (η : Environment S Γ),
    eval (.var v) η = η τ v
  disj_eq : ∀ {Γ : List Ty} (φ ψ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    eval (.disj φ ψ) η s = max (eval φ η s) (eval ψ η s)
  conj_eq : ∀ {Γ : List Ty} (φ ψ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    eval (.conj φ ψ) η s = min (eval φ η s) (eval ψ η s)
  threshold_eq : ∀ {Γ : List Ty} (φ : Formula AP Γ .prop) (J : Threshold)
      (η : Environment S Γ) (s : S),
    eval (.threshold φ J) η s = indicator (J.holds (eval φ η s))
  box_eq : ∀ {Γ : List Ty} (φ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    eval (.box φ) η s = ⨅ t : S, ⨅ (_ : 0 < M.transition s t), eval φ η t
  diamond_eq : ∀ {Γ : List Ty} (φ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    eval (.diamond φ) η s = ⨆ t : S, ⨆ (_ : 0 < M.transition s t), eval φ η t
  next_eq : ∀ {Γ : List Ty} (φ : Formula AP Γ .prop) (η : Environment S Γ) (s : S),
    (eval (.next φ) η s : ℝ) = ∑ t : S, (M.transition s t).toReal * (eval φ η t : ℝ)
  mu_eq : ∀ {Γ : List Ty} {τ : Ty} (φ : Formula AP (τ :: Γ) τ) (η : Environment S Γ),
    eval (.mu φ) η = ((eval φ).comp (extendHom η)).lfp
  nu_eq : ∀ {Γ : List Ty} {τ : Ty} (φ : Formula AP (τ :: Γ) τ) (η : Environment S Γ),
    eval (.nu φ) η = ((eval φ).comp (extendHom η)).gfp
  lam_eq : ∀ {Γ : List Ty} {σ τ : Ty} (φ : Formula AP (σ :: Γ) τ)
      (η : Environment S Γ),
    eval (.lam φ) η = (eval φ).comp (extendHom η)
  app_eq : ∀ {Γ : List Ty} {σ τ : Ty} (φ : Formula AP Γ (.arrow σ τ))
      (ψ : Formula AP Γ σ) (η : Environment S Γ),
    eval (.app φ ψ) η = OrderHom.toFun (eval φ η : Domain S σ →o Domain S τ) (eval ψ η)

def Semantics.satisfies {S AP : Type} [Fintype S] {M : Cslib.Probabilistic.DTMC S AP}
    (E : Semantics M) (φ : Formula AP [] .prop) : Prop :=
  E.eval φ (emptyEnvironment S) M.initial = 1

/-- A finite-table model-checking input. The atomic alphabet contains the formula's atoms
and their negations; labels are Boolean tables and transition entries are rational. -/
structure ModelCheckingInput where
  stateCount : ℕ
  atomCount : ℕ
  chain : Cslib.Probabilistic.DTMC (Fin stateCount) (Fin atomCount)
  probabilities : Fin stateCount → Fin stateCount → ℚ
  probabilities_nonneg : ∀ s t, 0 ≤ probabilities s t
  probabilities_le_one : ∀ s t, probabilities s t ≤ 1
  row_sum : ∀ s, ∑ t, probabilities s t = 1
  transition_eq : ∀ s t, chain.transition s t = ENNReal.ofReal (probabilities s t : ℝ)
  labels : Fin stateCount → Fin atomCount → Bool
  label_eq : ∀ s p, p ∈ chain.label s ↔ labels s p = true
  negAP : Fin atomCount → Fin atomCount
  label_negation : ∀ s p, negAP p ∈ chain.label s ↔ p ∉ chain.label s
  formula : Formula (Fin atomCount) [] .prop

/-- The model-checking question is whether the closed ground formula has initial value one. -/
def ModelCheckingInput.problem (I : ModelCheckingInput) (E : Semantics I.chain) : Prop :=
  E.satisfies I.formula

def groundVar : (n : ℕ) → ℕ → Option (TypedVar (List.replicate n Ty.prop) Ty.prop)
  | 0, _ => none
  | _ + 1, 0 => some .zero
  | n + 1, i + 1 => (groundVar n i).map TypedVar.succ

/-- Embed the existing modal μ-calculus syntax when all variables are in scope.
Boolean constants are expressed using an atom and its negation. -/
def ofMuFormula {AP : Type} (negAP : AP → AP) (p : AP)
    (φ : Cslib.Modal.MuCalculus.MuFormula AP) (n : ℕ) :
    Option (Formula AP (List.replicate n Ty.prop) Ty.prop) :=
  match φ with
  | .atom a => some (.atom a)
  | .natom a => some (.atom (negAP a))
  | .var i => (groundVar n i).map Formula.var
  | .bot => some (.conj (.atom p) (.atom (negAP p)))
  | .top => some (.disj (.atom p) (.atom (negAP p)))
  | .and φ ψ => do
      return .conj (← ofMuFormula negAP p φ n) (← ofMuFormula negAP p ψ n)
  | .or φ ψ => do
      return .disj (← ofMuFormula negAP p φ n) (← ofMuFormula negAP p ψ n)
  | .box φ => (ofMuFormula negAP p φ n).map Formula.box
  | .dia φ => (ofMuFormula negAP p φ n).map Formula.diamond
  | .mu φ => (ofMuFormula negAP p φ (n + 1)).map Formula.mu
  | .nu φ => (ofMuFormula negAP p φ (n + 1)).map Formula.nu

/-- Probabilistic higher-order fixpoint logic (PHFL): for every finite labeled Markov chain
whose atomic propositions are closed under negation, supply the quantitative interpretation
of its intrinsically well-typed formulas satisfying every clause of `Semantics`.
`DTMC` supplies the initial state and normalized transition PMFs; finiteness is explicit and
nonemptiness follows from the initial state. `Ty.order` and `Formula.order` specify type and
formula order, `MuPFormula` is the order-zero probabilistic μ-calculus, and `ofMuFormula`
reuses the modal μ-calculus syntax. `Semantics.satisfies` specifies closed ground satisfaction;
`ModelCheckingInput.problem` specifies model checking from finite rational and Boolean tables.
Arrow domains are complete lattices of monotone functions; no continuity is required.
Source: Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic",
Logical Methods in Computer Science 17(4), 2021, paper 15, Definition 2.1, Sections 2.2–2.3,
Theorem 2.9 and Definition 3.1; arXiv:2011.14303v4,
https://arxiv.org/abs/2011.14303v4 and https://doi.org/10.46298/lmcs-17(4:15)2021. -/
public def_wanted probabilisticHigherOrderFixpointLogic (S AP : Type) [Fintype S]
    (M : Cslib.Probabilistic.DTMC S AP) (negAP : AP → AP)
    (hneg : ∀ s p, negAP p ∈ M.label s ↔ p ∉ M.label s) : Semantics M

end MathlibExt.Logic.ProbabilisticHigherOrderFixpointLogicWanted
