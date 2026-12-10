/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ModelTheory.PrenexReduction
public import Mathlib.ModelTheory.Satisfiability

@[expose] public section

universe u v w

namespace MathlibExt.Logic.SkolemizationWanted

open FirstOrder FirstOrder.Language

/-- Transport a surface formula along a language homomorphism. -/
def mapLanguagePrenex {L L' : Language.{u, v}} {α : Type*} (φ : L →ᴸ L') :
    ∀ {n}, PrenexFormula L α n → PrenexFormula L' α n
  | _, .bot => .bot
  | _, .equal s t => .equal (φ.onTerm s) (φ.onTerm t)
  | _, .rel r ts => .rel (φ.onRelation r) fun i => φ.onTerm (ts i)
  | _, .neg ψ => .neg (mapLanguagePrenex φ ψ)
  | _, .conj ψ χ => .conj (mapLanguagePrenex φ ψ) (mapLanguagePrenex φ χ)
  | _, .disj ψ χ => .disj (mapLanguagePrenex φ ψ) (mapLanguagePrenex φ χ)
  | _, .imp ψ χ => .imp (mapLanguagePrenex φ ψ) (mapLanguagePrenex φ χ)
  | _, .iff ψ χ => .iff (mapLanguagePrenex φ ψ) (mapLanguagePrenex φ χ)
  | _, .quant q ψ => .quant q (mapLanguagePrenex φ ψ)

/-- `n` nested universal quantifiers over a body already under `n` binders. -/
def univPrefix {L' : Language.{u, v}} :
    (n : ℕ) → PrenexFormula L' Empty n → PrenexFormula L' Empty 0
  | 0, F => F
  | n + 1, F => univPrefix n (.quant .all F)

/-- The Skolem term `f(x₀, …, xₙ₋₁)` at depth `d'`, with the universal
variables value-cast into the larger bound-variable type. -/
def skolemTerm {L S : Language.{u, v}} (n : ℕ) (f : (L.sum S).Functions n)
    (d' : ℕ) (hle : n ≤ d') : (L.sum S).Term (Empty ⊕ Fin d') :=
  .func f fun j => .var (Sum.inr ⟨j.val, by have hj := j.isLt; omega⟩)

/-- The variable map substituting the Skolem term for the bound variable of
value `n` (the Skolemized existential) and shifting higher indices down. -/
def skolemVarMap {L S : Language.{u, v}} (n : ℕ) (f : (L.sum S).Functions n)
    {d d' : ℕ} (h : d = d' + 1) (hlt : n < d) :
    Empty ⊕ Fin d → (L.sum S).Term (Empty ⊕ Fin d')
  | Sum.inl e => .var (Sum.inl e)
  | Sum.inr i =>
    if hlt' : i.val < n then .var (Sum.inr ⟨i.val, by have hi := i.isLt; omega⟩)
    else if heq : i.val = n then skolemTerm n f d' (by omega)
    else .var (Sum.inr ⟨i.val - 1, by have hi := i.isLt; omega⟩)

/-- Substitute the Skolem term for the bound variable of value `n`, shifting
higher bound indices down past any inner binders. -/
def skolemSubst {L S : Language.{u, v}} (n : ℕ) (f : (L.sum S).Functions n)
    {d d' : ℕ} (h : d = d' + 1) (hlt : n < d) :
    PrenexFormula (L.sum S) Empty d → PrenexFormula (L.sum S) Empty d'
  | .bot => .bot
  | .equal s t => .equal (s.subst (skolemVarMap n f h hlt)) (t.subst (skolemVarMap n f h hlt))
  | .rel r ts => .rel r fun i => (ts i).subst (skolemVarMap n f h hlt)
  | .neg ψ => .neg (skolemSubst n f h hlt ψ)
  | .conj ψ χ => .conj (skolemSubst n f h hlt ψ) (skolemSubst n f h hlt χ)
  | .disj ψ χ => .disj (skolemSubst n f h hlt ψ) (skolemSubst n f h hlt χ)
  | .imp ψ χ => .imp (skolemSubst n f h hlt ψ) (skolemSubst n f h hlt χ)
  | .iff ψ χ => .iff (skolemSubst n f h hlt ψ) (skolemSubst n f h hlt χ)
  | .quant q ψ => .quant q (skolemSubst n f (d := d + 1) (d' := d' + 1) (by omega) (by omega) ψ)

/-- A Skolem symbol occurs in a term if it appears as a function symbol. -/
def termContainsSkolem {L S : Language.{u, v}} {α : Type*} {n : ℕ} (s : S.Functions n) :
    (L.sum S).Term α → Prop
  | .var _ => False
  | @Term.func _ _ l g ts =>
    ((⟨l, g⟩ : Σ l, (L.sum S).Functions l) =
      ⟨n, (LHom.sumInr : S →ᴸ L.sum S).onFunction s⟩) ∨
      ∃ i, termContainsSkolem s (ts i)

/-- A Skolem symbol occurs in a surface formula if it occurs in any of its terms. -/
def formulaContainsSkolem {L S : Language.{u, v}} {n : ℕ} (s : S.Functions n) :
    ∀ {m}, PrenexFormula (L.sum S) Empty m → Prop
  | _, .bot => False
  | _, .equal t₁ t₂ => termContainsSkolem s t₁ ∨ termContainsSkolem s t₂
  | _, .rel _ ts => ∃ i, termContainsSkolem s (ts i)
  | _, .neg ψ => formulaContainsSkolem s ψ
  | _, .conj ψ χ => formulaContainsSkolem s ψ ∨ formulaContainsSkolem s χ
  | _, .disj ψ χ => formulaContainsSkolem s ψ ∨ formulaContainsSkolem s χ
  | _, .imp ψ χ => formulaContainsSkolem s ψ ∨ formulaContainsSkolem s χ
  | _, .iff ψ χ => formulaContainsSkolem s ψ ∨ formulaContainsSkolem s χ
  | _, .quant _ ψ => formulaContainsSkolem s ψ

/-- A formula has no existential quantifiers; universal quantifiers are allowed. -/
def IsExistentialFree {L' : Language.{u, v}} {α : Type*} :
    ∀ {m}, PrenexFormula L' α m → Prop
  | _, .bot => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .neg ψ => IsExistentialFree ψ
  | _, .conj ψ χ => IsExistentialFree ψ ∧ IsExistentialFree χ
  | _, .disj ψ χ => IsExistentialFree ψ ∧ IsExistentialFree χ
  | _, .imp ψ χ => IsExistentialFree ψ ∧ IsExistentialFree χ
  | _, .iff ψ χ => IsExistentialFree ψ ∧ IsExistentialFree χ
  | _, .quant .all ψ => IsExistentialFree ψ
  | _, .quant .ex _ => False

/-- One Skolemization step at the top of a prenex sentence: rewrite
`∀x₁ … ∀xₙ ∃y F'` to `∀x₁ … ∀xₙ F' {y ↦ s(x₁, …, xₙ)}` for a Skolem symbol `s`
that does not occur in the source formula. -/
inductive SkolemStep {L S : Language.{u, v}} :
    PrenexFormula (L.sum S) Empty 0 → PrenexFormula (L.sum S) Empty 0 → Prop
  | mk (n : ℕ) (F' : PrenexFormula (L.sum S) Empty (n + 1)) (s : S.Functions n)
      (hfresh : ¬ formulaContainsSkolem s (univPrefix n (.quant .ex F'))) :
      SkolemStep (univPrefix n (.quant .ex F'))
        (univPrefix n (skolemSubst n ((LHom.sumInr : S →ᴸ L.sum S).onFunction s)
          (d := n + 1) (d' := n) rfl (Nat.lt_succ_self n) F'))

/-- **Skolemization preserves satisfiability.** Let `F` be a closed formula over a
signature `Σ`, let `G` be a prenex form of `F` produced by the prenex transformation
(`F ⇒ₚ* G`, so `F` and `G` are equivalent), and let `G ⇒ₛ* H` with `H` in prenex form
without existential quantifiers, over `Σ'`, the extension of `Σ` by the Skolem functions
(here `Σ'` is `L.sum S` with `S` an algebraic language of Skolem function symbols, and
each step rewrites `∀x₁ … ∀xₙ ∃y F'` to `∀x₁ … ∀xₙ F'{y ↦ s(x₁, …, xₙ)}` for a Skolem
symbol `s` fresh for the source formula). Structures have nonempty universes, as for the
prenex transformation. Then `H ⊨ G`, and `G` is satisfiable over `Σ` if and only if `H`
is satisfiable over `Σ'`; the converse entailment fails in general, witnessed below by a
Skolemization with a model of `G` that is not a model of `H`.

Source: U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for
Informatics, winter semester 2019/20,
<https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section 3.5, Skolemization
and Theorem 3.9 (ii) and (iii). -/
public theorem_wanted skolemization_preserves_satisfiability
    (L S : Language.{u, v}) (hS : S.IsAlgebraic)
    (F G : PrenexFormula L Empty 0)
    (h_red : Relation.ReflTransGen PrenexFormula.Step F G)
    (hG : G.IsPrenex)
    (H : PrenexFormula (L.sum S) Empty 0)
    (h_skol : Relation.ReflTransGen SkolemStep
      (mapLanguagePrenex (LHom.sumInl : L →ᴸ L.sum S) G) H)
    (hH_prenex : H.IsPrenex)
    (hH_noex : IsExistentialFree H) :
    (∀ (M : Type w) [Nonempty M] [(L.sum S).Structure M],
      M ⊨ H.toBoundedFormula →
        M ⊨ (LHom.sumInl : L →ᴸ L.sum S).onSentence G.toBoundedFormula)
    ∧ (({G.toBoundedFormula} : L.Theory).IsSatisfiable ↔
      ({H.toBoundedFormula} : (L.sum S).Theory).IsSatisfiable)
    ∧ ∃ (L₀ S₀ : Language.{0, 0}) (G₀ : PrenexFormula L₀ Empty 0)
      (H₀ : PrenexFormula (L₀.sum S₀) Empty 0),
      G₀.IsPrenex ∧
      Relation.ReflTransGen SkolemStep
        (mapLanguagePrenex (LHom.sumInl : L₀ →ᴸ L₀.sum S₀) G₀) H₀ ∧
      H₀.IsPrenex ∧ IsExistentialFree H₀ ∧
      ∃ (M₀ : Type 0) (_ : Nonempty M₀) (_ : (L₀.sum S₀).Structure M₀),
        M₀ ⊨ (LHom.sumInl : L₀ →ᴸ L₀.sum S₀).onSentence G₀.toBoundedFormula ∧
          ¬ M₀ ⊨ H₀.toBoundedFormula

end MathlibExt.Logic.SkolemizationWanted
