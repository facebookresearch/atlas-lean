/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.TypedBackgroundTheory
public import Mathlib.Data.Set.Finite.Basic

/-!
# Essentially uninterpreted clauses

The variable immediately below a symbol matters: an interpreted symbol higher in the term
need not prevent membership in the fragment. Clause-variable positions are local to a clause;
argument positions of the same symbol are shared throughout the clause set.

Source: Y. Ge and L. de Moura, [Complete instantiation for quantified formulas in satisfiability
modulo theories](https://leodemoura.github.io/files/ci.pdf), CAV 2009, §2–3.
-/

@[expose] public section

namespace Cslib.Logic.EssentiallyUninterpreted

open TypedFirstOrder

universe u v w

variable {σ : Type u} {L : Signature.{u, v} σ} {V : σ → Type w}

/-- The symbols not interpreted by the fixed background theory. Equality is always interpreted. -/
structure FreeSymbols (L : Signature.{u, v} σ) where
  function {d s} : L.Functions d s → Prop
  relation {d} : L.Relations d → Prop

/-- A function or predicate argument position, indexed by the sort of its argument. -/
inductive Position (L : Signature.{u, v} σ) : σ → Type (max u v) where
  | func {d s} (f : L.Functions d s) (i : Fin d.length) : Position L (d.get i)
  | rel {d} (r : L.Relations d) (i : Fin d.length) : Position L (d.get i)

/-- The symbol owning this argument position is uninterpreted. -/
def Position.isFree (U : FreeSymbols L) {s} : Position L s → Prop
  | .func f _ => U.function f
  | .rel r _ => U.relation r

/-- A signed atomic formula's unsigned part. Its variables are implicitly universal in a clause. -/
inductive Atom (L : Signature.{u, v} σ) (V : σ → Type w) where
  | equal {s} (lhs rhs : Term L V [] s)
  | rel {d} (r : L.Relations d) (args : (i : Fin d.length) → Term L V [] (d.get i))

/-- A finite disjunction of signed atoms; `true` is positive and `false` negative. -/
abbrev Clause (L : Signature.{u, v} σ) (V : σ → Type w) := List (Bool × Atom L V)

/-- A term occurrence together with its immediate parent position (`none` for equality). -/
abbrev Site (L : Signature.{u, v} σ) (V : σ → Type w) :=
  (s : σ) × Option (Position L s) × Term L V [] s

/-- All sites in a term, including the occurrence of the term itself. -/
def termSites {s} (p : Option (Position L s)) (t : Term L V [] s) : Set (Site L V) :=
  {site | site = ⟨s, p, t⟩ ∨ match t with
    | .free _ => False
    | .bound i => nomatch i
    | .app f ts => ∃ i, site ∈ termSites (some (.func f i)) (ts i)}

/-- The sites of both sides of equality or of the arguments of a predicate. -/
def Atom.sites : Atom L V → Set (Site L V)
  | .equal l r => termSites none l ∪ termSites none r
  | .rel r ts => {q | ∃ i, q ∈ termSites (some (.rel r i)) (ts i)}

/-- The sites in any literal of the clause, irrespective of its polarity. -/
def Clause.sites (C : Clause L V) : Set (Site L V) := {q | ∃ l ∈ C, q ∈ l.2.sites}

/-- Every variable occurrence is an immediate argument of an uninterpreted symbol.

Source: Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in satisfiability
modulo theories*, CAV 2009, LNCS 5643, pp. 306–320, §3, the definition of essentially uninterpreted
formulas. -/
def IsEssentiallyUninterpreted (U : FreeSymbols L) (F : List (Clause L V)) : Prop :=
  ∀ C ∈ F, ∀ {s} (x : V s) (p : Option (Position L s)),
    ⟨s, p, .free x⟩ ∈ C.sites → ∃ a, p = some a ∧ a.isFree U

/-- Original functions, plus a new nullary symbol precisely at sorts lacking a constant. -/
inductive SeedFunction (L : Signature.{u, v} σ) (d : List σ) (s : σ) : Type v where
  | original (f : L.Functions d s)
  | fresh (nullary : d = []) (h : IsEmpty (L.Functions [] s))

/-- The conservative signature extension in which the seed constants can be chosen. -/
def seededSignature (L : Signature.{u, v} σ) : Signature.{u, v} σ where
  Functions := SeedFunction L
  Relations := L.Relations

/-- A closed term in the extended signature. -/
abbrev Ground (L : Signature.{u, v} σ) (s : σ) :=
  Term (seededSignature L) (fun _ => Empty) [] s

/-- The ground term denoted by a nullary symbol, not by an arbitrary compound term. -/
def seedTerm {s} (a : SeedFunction L [] s) : Ground L s := .app a (fun i => Fin.elim0 i)

/-- Every sort has an eligible seed; when the sort already has constants, only those qualify. -/
theorem seed_exists (L : Signature.{u, v} σ) (s : σ) : Nonempty (SeedFunction L [] s) := by
  by_cases h : Nonempty (L.Functions [] s)
  · exact h.elim fun a => ⟨.original a⟩
  · exact ⟨.fresh rfl ⟨fun a => h ⟨a⟩⟩⟩

/-- A partial simultaneous substitution. Unused variables need not receive any ground term. -/
abbrev Grounding (L : Signature.{u, v} σ) (V : σ → Type w) := ∀ s, V s → Option (Ground L s)

/-- The graph of simultaneous ground substitution; all occurrences consult the same assignment. -/
inductive Grounds (ρ : Grounding L V) : {s : σ} → Term L V [] s → Ground L s → Prop where
  | var {s} {x : V s} {g} : ρ s x = some g → Grounds ρ (.free x) g
  | app {d s} {f : L.Functions d s} {ts gs} :
    (∀ i, Grounds ρ (ts i) (gs i)) → Grounds ρ (.app f ts) (.app (.original f) gs)

/-- A variable of one clause or a shared symbol position, indexing a set of ground terms. -/
inductive Slot (F : List (Clause L V)) : σ → Type (max u v w) where
  | var (k : Fin F.length) {s} (x : V s) : Slot F s
  | arg {s} (p : Position L s) : Slot F s

/-- A variable is active only when it occurs in the clause; an argument slot belongs to a
free symbol. Ambient variable names that never occur are not variables of the system. -/
def Slot.Active {F : List (Clause L V)} (U : FreeSymbols L) {s} : Slot F s → Prop
  | .var k x => ∃ p, ⟨s, p, .free x⟩ ∈ F[k].sites
  | .arg p => p.isFree U

/-- A family of sets of ground terms, one for each sort-correct slot. -/
abbrev Domains (F : List (Clause L V)) := ∀ {s}, Slot F s → Set (Ground L s)

/-- Every value actually assigned lies in the domain of that variable of this clause. -/
def Allowed {F : List (Clause L V)} (D : Domains F) (k : Fin F.length)
    (ρ : Grounding L V) : Prop := ∀ s x g, ρ s x = some g → g ∈ D (.var k x)

/-- `D` satisfies the occurrence constraints and contains the seeds: `seeds j ⊆ D j` for every
slot `j`; `D (var k x) = D (arg p)` whenever the variable `x` of clause `k` is the immediate
argument at the free position `p`; and every ground instance, under an assignment allowed by `D`,
of an application occurring at a free position `p` of clause `k` lies in `D (arg p)`.

Source: Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in satisfiability
modulo theories*, CAV 2009, LNCS 5643, pp. 306–320, §3, the set constraints `Δ_F`. -/
structure Solution {F : List (Clause L V)} (U : FreeSymbols L) (seeds D : Domains F) : Prop where
  seeded {s} (j : Slot F s) : seeds j ⊆ D j
  variable_eq (k : Fin F.length) {s} (p : Position L s) (x : V s) :
    p.isFree U → ⟨s, some p, .free x⟩ ∈ F[k].sites → D (.var k x) = D (.arg p)
  application (k : Fin F.length) {s d} (p : Position L s) (f : L.Functions d s) (ts) :
    p.isFree U → ⟨s, some p, .app f ts⟩ ∈ F[k].sites →
    ∀ (ρ : Grounding L V) (g : Ground L s), Allowed D k ρ → Grounds ρ (.app f ts) g → g ∈ D (.arg p)

/-- Intersection of all families satisfying the constraints. -/
def leastDomains {F : List (Clause L V)} (U : FreeSymbols L) (seeds : Domains F) : Domains F :=
  fun j => {g | ∀ D : Domains F, Solution U seeds D → g ∈ D j}

/-- The intersection is contained pointwise in every solution. -/
theorem leastDomains_le {F : List (Clause L V)} {U : FreeSymbols L} {seeds D : Domains F}
    (h : Solution U seeds D) {s} (j : Slot F s) : leastDomains U seeds j ⊆ D j :=
  fun _ hg => hg D h

/-- The intersection is itself a solution, including the simultaneous-substitution rules. -/
theorem leastDomains_solution {F : List (Clause L V)} (U : FreeSymbols L) (seeds : Domains F) :
    Solution U seeds (leastDomains U seeds) where
  seeded j g hg D h := h.seeded j hg
  variable_eq k _ p x hp hx := by
    ext g
    constructor
    · intro hg D h
      rw [← h.variable_eq k p x hp hx]
      exact hg D h
    · intro hg D h
      rw [h.variable_eq k p x hp hx]
      exact hg D h
  application k _ _ p f ts hp hs ρ g hρ hg D h :=
    h.application k p f ts hp hs ρ g (fun s x t ht => hρ s x t ht D h) hg

/-- The unaugmented least solution of the occurrence constraints. -/
def initialDomains {F : List (Clause L V)} (U : FreeSymbols L) : Domains F :=
  leastDomains U (fun _ => ∅)

/-- Choice of a constant of the appropriate sort for each set that might need seeding. -/
abbrev Seeds (F : List (Clause L V)) := ∀ {s}, Slot F s → SeedFunction L [] s

/-- Add a constant exactly at active slots whose initial least solution was empty. -/
def addedSeeds {F : List (Clause L V)} (U : FreeSymbols L) (a : Seeds F) : Domains F :=
  fun j => {g | j.Active U ∧ ¬ (initialDomains U j).Nonempty ∧ g = seedTerm (a j)}

/-- The least solution of the occurrence constraints with the added seeds (`addedSeeds`).

Source: Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in satisfiability
modulo theories*, CAV 2009, LNCS 5643, pp. 306–320, §3, the least solution of `Δ_F`, with
constraints `a ∈ S` added to make every set nonempty. -/
def relevantDomains {F : List (Clause L V)} (U : FreeSymbols L) (a : Seeds F) : Domains F :=
  leastDomains U (addedSeeds U a)

/-- Adding seeds preserves every term in the initial least solution. -/
theorem initialDomains_le_relevantDomains {F : List (Clause L V)} (U : FreeSymbols L)
    (a : Seeds F) {s} (j : Slot F s) : initialDomains U j ⊆ relevantDomains U a j := by
  have h := leastDomains_solution U (addedSeeds U a)
  exact leastDomains_le { h with seeded := fun _ => Set.empty_subset _ } j

/-- No active slot remains empty after augmentation and closure. -/
theorem relevantDomains_nonempty {F : List (Clause L V)} (U : FreeSymbols L) (a : Seeds F)
    {s} (j : Slot F s) (hj : j.Active U) : (relevantDomains U a j).Nonempty := by
  by_cases h : (initialDomains U j).Nonempty
  · exact h.mono (initialDomains_le_relevantDomains U a j)
  · exact ⟨seedTerm (a j), (leastDomains_solution U (addedSeeds U a)).seeded j ⟨hj, h, rfl⟩⟩

/-- An atom embedded into typed first-order syntax. -/
def Atom.toFormula : Atom L V → Formula L V []
  | .equal l r => .equal l r
  | .rel r ts => .atom r ts

/-- A clause holds if some literal is true: a positive literal whose atom holds, or a negative
literal whose atom fails. The empty clause never holds. The assignments here are for the free
variables of the displayed clause. -/
def Clause.Holds (C : Clause L V) (M : Interpretation L) (v : ∀ s, V s → M.Carrier s) : Prop :=
  ∃ l ∈ C, (l.1 = true ↔ l.2.toFormula.Realize M v (fun {s} (i : BoundVariable [] s) => nomatch i))

/-- Grounding an atom preserves equality or the predicate symbol and substitutes its arguments. -/
inductive GroundsAtom (ρ : Grounding L V) :
    Atom L V → Atom (seededSignature L) (fun _ => Empty) → Prop where
  | equal {s} {l r : Term L V [] s} {l' r'} :
    Grounds ρ l l' → Grounds ρ r r' → GroundsAtom ρ (.equal l r) (.equal l' r')
  | rel {d} {r : L.Relations d} {ts gs} :
    (∀ i, Grounds ρ (ts i) (gs i)) → GroundsAtom ρ (.rel r ts) (.rel r gs)

/-- The set `F*` of ground instances: the clauses obtained from a clause of `F` by one
substitution allowed by the relevant domains, applied to every literal with its sign kept.

Source: Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in satisfiability
modulo theories*, CAV 2009, LNCS 5643, pp. 306–320, §3, the definition of `F*`. -/
def groundInstances (F : List (Clause L V)) (U : FreeSymbols L) (a : Seeds F) :
    Set (Clause (seededSignature L) (fun _ => Empty)) :=
  {C | ∃ (k : Fin F.length) (ρ : Grounding L V), Allowed (relevantDomains U a) k ρ ∧
    List.Forall₂ (fun l g => l.1 = g.1 ∧ GroundsAtom ρ l.2 g.2) F[k] C}

/-- The finite essentially uninterpreted fragment: `F` is essentially uninterpreted and the
relevant domain of every active clause variable is finite.

Source: Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in satisfiability
modulo theories*, CAV 2009, LNCS 5643, pp. 306–320, §3, the finite essentially uninterpreted
fragment (FEU). -/
def IsFiniteEssentiallyUninterpreted (F : List (Clause L V)) (U : FreeSymbols L)
    (a : Seeds F) : Prop :=
  IsEssentiallyUninterpreted U F ∧ ∀ (k : Fin F.length) (s) (x : V s),
    (Slot.var k x).Active U → (relevantDomains U a (.var k x)).Finite

/-- Stratification of the generated constraints: some level function on slots gives a bare
variable and its argument position equal levels, and gives the position of a composite argument
a level strictly below that of each clause variable occurring in that argument.

Source: Y. Ge and L. de Moura, *Complete instantiation for quantified formulas in satisfiability
modulo theories*, CAV 2009, LNCS 5643, pp. 306–320, §3, the definition of a stratified `Δ_F`. -/
def IsStratified (F : List (Clause L V)) (U : FreeSymbols L) : Prop :=
  ∃ level : ∀ {s}, Slot F s → ℕ, ∀ (k : Fin F.length) {s} (p : Position L s), p.isFree U →
    (∀ x : V s, ⟨s, some p, .free x⟩ ∈ F[k].sites → level (.var k x) = level (.arg p)) ∧
    (∀ {d} (f : L.Functions d s) ts, ⟨s, some p, .app f ts⟩ ∈ F[k].sites →
      ∀ {t} (x : V t) q, ⟨t, q, .free x⟩ ∈ termSites none (.app f ts) →
        level (.arg p) < level (.var k x))

end Cslib.Logic.EssentiallyUninterpreted
