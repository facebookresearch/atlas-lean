/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.Rewriting.Confluence
public import Mathlib.ModelTheory.Syntax

import Mathlib.Data.Finset.Piecewise

/-!
# Equational theories and convergent subterm theories

Over a finite set of finite-arity function symbols, an equational theory `E` is a set of pairs of
first-order terms. The dependent sum `Σ n, L.Functions n` counts all symbols across all arities.
Terms distinguish variables from rigid names, and both from nullary symbols.
`EqModulo E` is the least equivalence containing every substitution instance of an equation in `E`
and preserved by all function symbols. Substitutions replace finitely many variables and fix names.

`IsConvergentSubtermTheory E` requires finitely many equations, no names on either side of any rule,
and a right side that is either a proper subterm of the left side or a nullary signature symbol.
The contextual rewrite relation oriented from left to right must terminate and be confluent. We use
this relation on all terms, including closed terms (which can still contain names). Under those
hypotheses, equality modulo `E` is equality of normal forms, with no evaluation strategy assumed.
The types of variables and names need not be infinite.

## References

- Véronique Cortier and Steve Kremer, *Formal Models and Techniques for Analyzing Security
  Protocols: A Tutorial*, Foundations and Trends in Programming Languages 1(3) (2014), 151–267,
  §3.1 (terms and substitutions) and §4.1.1 (equational theories).
- Martín Abadi and Véronique Cortier, *Deciding knowledge in security protocols under equational
  theories*, Theoretical Computer Science 367(1–2) (2006), 2–32, §4.1, Definition 1 and the
  normal-form characterization immediately following it; §4.2 gives examples.
-/

@[expose] public section

namespace Cslib.AppliedPiCalculus

open FirstOrder Function Relation
open Cslib.Semantics.Rewriting

variable {L : Language} {X N : Type*}

/-- **Variable substitution.** In a term `L.Term (X ⊕ N)`, left leaves are variables and right
leaves are rigid names. A substitution maps variables to terms and is the identity outside a finite
set; names are not in its domain. Only the function symbols of `L` are used. -/
structure Substitution (L : Language) (X N : Type*) where
  /-- The replacement for each variable. -/
  toFun : X → L.Term (X ⊕ N)
  /-- Only finitely many replacements differ from the original variable. -/
  finite_support : {x | toFun x ≠ .var (.inl x)}.Finite

local notation "Msg" => L.Term (X ⊕ N)

/-- **Applying a substitution.** Replace each variable by its assigned term, keeping each name and
function symbol unchanged. Replacement terms are inserted as given, not substituted recursively. -/
def Substitution.apply (σ : Substitution L X N) (t : Msg) : Msg :=
  t.subst (Sum.elim σ.toFun (Language.Term.var ∘ Sum.inr))

/-- **Substitution fixes signature constants.** A nullary function has no arguments to substitute,
so its term is unchanged under every variable substitution. -/
@[simp] theorem Substitution.apply_constant (σ : Substitution L X N) (c : L.Constants) :
    σ.apply c.term = c.term :=
  congrArg (Language.Term.func (L := L) (l := 0) c) (Subsingleton.elim _ _)

/-- **Contextual rewriting.** A step replaces one occurrence of `σ(l)` by `σ(r)`, for `(l, r) ∈ E`
and a finite-support variable substitution `σ`. It may occur at the root or within any argument of
any function symbol. Equations are oriented from their first term to their second. -/
inductive ContextualRewrite (E : Set (Msg × Msg)) : Msg → Msg → Prop
  | root {l r : Msg} (h : (l, r) ∈ E) (σ : Substitution L X N) :
      ContextualRewrite E (σ.apply l) (σ.apply r)
  | arg {k : ℕ} (f : L.Functions k) (ts : Fin k → Msg) (i : Fin k) {s t : Msg} :
      ContextualRewrite E s t →
        ContextualRewrite E (.func f (update ts i s)) (.func f (update ts i t))

/-- **Equality modulo an equational theory.** Over a finite signature, `EqModulo E` for a set `E`
of equations is the equivalence closure of left-to-right contextual rewriting.
Equivalently, it is the least equivalence containing all variable-substitution instances of `E`
and preserved by all function symbols (Cortier and Kremer, §4.1.1). Finiteness here refers to the
set of symbols across all arities: `E` itself need not be finite or name-free. When `E` is empty,
conversion is syntactic equality. -/
def EqModulo [Finite (Σ n, L.Functions n)] (E : Set (Msg × Msg)) : Msg → Msg → Prop :=
  EqvGen (ContextualRewrite E)

section

variable [Finite (Σ n, L.Functions n)]

private theorem eqModulo_update {E : Set (Msg × Msg)} {k : ℕ}
    (f : L.Functions k) (ts : Fin k → Msg) (i : Fin k) {s t : Msg} (h : EqModulo E s t) :
    EqModulo E (.func f (update ts i s)) (.func f (update ts i t)) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (.arg f ts i h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem eqModulo_func {E : Set (Msg × Msg)} {k : ℕ} (f : L.Functions k)
    (ts us : Fin k → Msg) (h : ∀ i, EqModulo E (ts i) (us i)) :
    EqModulo E (.func f ts) (.func f us) := by
  have go (s : Finset (Fin k)) : EqModulo E (.func f ts) (.func f (s.piecewise us ts)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty]
      exact .refl _
    | insert i s hi ih =>
      rw [Finset.piecewise_insert]
      have hstep := eqModulo_update f (s.piecewise us ts) i (h i)
      have hi' : s.piecewise us ts i = ts i := Finset.piecewise_eq_of_notMem s us ts hi
      rw [← hi', update_eq_self] at hstep
      exact .trans _ _ _ ih hstep
  simpa only [Finset.piecewise_univ] using go Finset.univ

/-- **Least equational congruence.** Over a finite signature, equality modulo any set `E` of
equations is the least relation (by inclusion) that is an equivalence, contains each
variable-substitution instance of a pair in `E`, and relates `f(ts)` to `f(us)` whenever it relates
`ts i` to `us i` for every `i`. This is Cortier and Kremer, §4.1.1. -/
theorem eqModulo_isLeast (E : Set (Msg × Msg)) :
    IsLeast {S : Msg → Msg → Prop | Equivalence S ∧
      (∀ ⦃l r⦄, (l, r) ∈ E → ∀ σ : Substitution L X N, S (σ.apply l) (σ.apply r)) ∧
      (∀ {k : ℕ} (f : L.Functions k) (ts us : Fin k → Msg),
        (∀ i, S (ts i) (us i)) → S (.func f ts) (.func f us))} (EqModulo E) := by
  refine ⟨⟨EqvGen.is_equivalence _, ?_, eqModulo_func⟩, ?_⟩
  · intro l r h σ
    exact .rel _ _ (.root h σ)
  rintro S ⟨hS, hroot, hfunc⟩ s t h
  apply hS.eqvGen_iff.mp
  refine EqvGen.mono (fun a b hab ↦ ?_) s t h
  induction hab with
  | root h σ => exact hroot h σ
  | arg f ts i _ ih =>
    apply hfunc
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [update_self] using ih
    · simpa only [update_of_ne hj] using hS.refl (ts j)

end

/-- **Proper subterm.** `ProperSubterm s t` means that starting at `t`, following a nonempty path of
function arguments reaches `s`. In particular a variable, a name, and a nullary symbol have no
proper subterms. -/
inductive ProperSubterm : Msg → Msg → Prop
  | arg {k : ℕ} (f : L.Functions k) (ts : Fin k → Msg) (i : Fin k) :
      ProperSubterm (ts i) (.func f ts)
  | descend {k : ℕ} (f : L.Functions k) (ts : Fin k → Msg) (i : Fin k) {s : Msg} :
      ProperSubterm s (ts i) → ProperSubterm s (.func f ts)

/-- **Convergent subterm theory.** Let `E` be a set of equations between terms over a finite
signature (finitely many symbols in total, across all arities). In the displayed orientation,
`E` is a convergent subterm theory if it is finite (possibly empty), both sides of every equation
have no free names, each right side is a proper subterm of its left side or a nullary signature
symbol, and contextual rewriting from left to right terminates and is confluent on all terms.
A name-free term is the relabelling into the left summand of a term on variables alone; a name
leaf is not a nullary signature symbol. Thus two terms are equal modulo `E` exactly when their
reachable normal forms agree (`eqModulo_iff_normalForm_eq`). This is Abadi and Cortier, §4.1,
Definition 1 and the characterization immediately following it. -/
structure IsConvergentSubtermTheory [Finite (Σ n, L.Functions n)] (E : Set (Msg × Msg)) : Prop where
  /-- The set of oriented equations is finite. -/
  finite : E.Finite
  /-- Both sides of each rule come from terms on variables alone. -/
  name_free : ∀ ⦃l r⦄, (l, r) ∈ E →
    (∃ p : L.Term X, p.relabel Sum.inl = l) ∧ (∃ q : L.Term X, q.relabel Sum.inl = r)
  /-- Each right side is a proper subterm of its left side or a signature constant. -/
  subterm_or_constant : ∀ ⦃l r⦄, (l, r) ∈ E → ProperSubterm r l ∨ ∃ c : L.Constants, c.term = r
  /-- No infinite sequence of left-to-right reductions exists (well-founded reverse steps). -/
  terminating : Terminating (ContextualRewrite E)
  /-- Reductions from a common source can be joined. -/
  confluent : Confluent (ContextualRewrite E)

/-- **Equality by normal forms.** For a convergent subterm theory `E` over a finite signature,
two terms `s` and `t`, open or closed, are equal modulo `E` if and only if their chosen reachable
normal forms are equal. Termination supplies the normal forms by classical choice and confluence
makes them unique; this is not a normalization algorithm. See Abadi and Cortier, §4.1, after
Definition 1. -/
theorem eqModulo_iff_normalForm_eq [Finite (Σ n, L.Functions n)] {E : Set (Msg × Msg)}
    (h : IsConvergentSubtermTheory E) (s t : Msg) :
    EqModulo E s t ↔
      (Normalizer.ofTerminating h.terminating).run s =
        (Normalizer.ofTerminating h.terminating).run t :=
  (Normalizer.ofTerminating h.terminating).convertible_iff_run_eq h.confluent

end Cslib.AppliedPiCalculus
