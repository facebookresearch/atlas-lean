/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Logic.SLDResolution
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

/-!
# Soundness of SLD resolution

Every atom of the computed instance of an SLD refutation is a logical consequence of the
program, and every ground atom with an SLD refutation lies in the least Herbrand model.

The first part is proved backwards along the derivation: the unifier of a step makes the selected
atom equal to the head of the input clause (the encoding used for unification is injective), and
the input clause, a variant of a program clause, holds in every model of the program. The second
part applies the first to the Herbrand model of the program, whose domain is the ground terms and
in which a ground atom holds when it lies in the least Herbrand model.
-/

@[expose] public section

namespace Cslib.LogicProgramming.SLD

universe u v w

/-- **The formula of an atom.** The atomic first-order formula `p(t₁, …, tₙ)` of an atom with
predicate symbol `p` and argument terms `t₁, …, tₙ`, with free variables in `ℕ`. -/
def atomFormula {L : FirstOrder.Language.{u, v}} (a : Atom L) : L.Formula ℕ :=
  a.predicate.formula a.args

/-- **The formula of a definite clause.** The clause `A ← B₁, …, Bₙ` read as the implication
`B₁ → ⋯ → Bₙ → A`. -/
def clauseFormula {L : FirstOrder.Language.{u, v}} (c : Clause L) : L.Formula ℕ :=
  (c.2.map atomFormula).foldr FirstOrder.Language.BoundedFormula.imp (atomFormula c.1)

/-- **Ground instances of a program.** The ground definite clauses `Aσ ← B₁σ, …, Bₙσ` obtained
from a clause `A ← B₁, …, Bₙ` of the program by a substitution `σ` whose terms have no
variables. -/
def groundInstances {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) :
    Set (DefiniteClause (Atom L)) :=
  {c | ∃ cl ∈ P, ∃ σ : Substitution L, (∀ x, (σ x).varFinset = ∅) ∧
    c.head = cl.1.subst σ ∧ c.body = cl.2.map fun a ↦ a.subst σ}

/-! ### Proof of soundness -/

section Soundness

open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language.{u, v}}

/-! #### Encodings for unification -/

/-- The head symbol and the argument list of a unification term built by `foldl node`. -/
private def spine {C : Type*} : Unification.Term C → Option C × List (Unification.Term C)
  | .var _ => (none, [])
  | .const c => (some c, [])
  | .node l r => ((spine l).1, (spine l).2 ++ [r])

private theorem spine_foldl {C : Type*} (l : List (Unification.Term C)) (t : Unification.Term C) :
    spine (l.foldl Unification.Term.node t) = ((spine t).1, (spine t).2 ++ l) := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih => simp [List.foldl, ih, spine]

private theorem subst_foldl {C : Type*} (s : Unification.Subst C)
    (l : List (Unification.Term C)) (t : Unification.Term C) :
    (l.foldl Unification.Term.node t).subst s =
      (l.map (·.subst s)).foldl Unification.Term.node (t.subst s) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp [List.foldl, ih]

private theorem spine_encodeTerm_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term ℕ) :
    spine (encodeTerm (.func f ts)) =
      (some (.inl ⟨n, f⟩), List.ofFn fun i ↦ encodeTerm (ts i)) := by
  simp [encodeTerm, spine_foldl, spine]

private theorem spine_encodeAtom (a : Atom L) :
    spine (encodeAtom a) =
      (some (.inr ⟨a.arity, a.predicate⟩), List.ofFn fun i ↦ encodeTerm (a.args i)) := by
  simp [encodeAtom, spine_foldl, spine]

private theorem encodeTerm_injective : Function.Injective (encodeTerm (L := L)) := by
  intro t₁
  induction t₁ with
  | var x =>
    intro t₂ h
    cases t₂ with
    | var y =>
      simp only [encodeTerm, Unification.Term.var.injEq] at h
      rw [h]
    | func g us =>
      have := congrArg spine h
      rw [spine_encodeTerm_func] at this
      simp [encodeTerm, spine] at this
  | func f ts ih =>
    intro t₂ h
    cases t₂ with
    | var y =>
      have := congrArg spine h
      rw [spine_encodeTerm_func] at this
      simp [encodeTerm, spine] at this
    | func g us =>
      have := congrArg spine h
      rw [spine_encodeTerm_func, spine_encodeTerm_func] at this
      simp only [Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at this
      obtain ⟨⟨rfl, hfg⟩, hts⟩ := this
      cases hfg
      have : ts = us := funext fun i => ih i (congrFun (List.ofFn_inj.mp hts) i)
      rw [this]

private theorem encodeAtom_injective : Function.Injective (encodeAtom (L := L)) := by
  rintro ⟨n, R, ts⟩ ⟨m, S, us⟩ h
  have := congrArg spine h
  rw [spine_encodeAtom, spine_encodeAtom] at this
  simp only [Prod.mk.injEq, Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at this
  obtain ⟨⟨rfl, hRS⟩, hts⟩ := this
  cases hRS
  have : ts = us := funext fun i => encodeTerm_injective (congrFun (List.ofFn_inj.mp hts) i)
  rw [this]

private theorem encodeTerm_subst (θ : Substitution L) (t : L.Term ℕ) :
    (encodeTerm t).subst (fun x ↦ encodeTerm (θ x)) = encodeTerm (t.subst θ) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [encodeTerm, subst_foldl, List.map_ofFn, Term.subst]
    congr 1
    exact congrArg List.ofFn (funext fun i => ih i)

private theorem encodeAtom_subst (θ : Substitution L) (a : Atom L) :
    (encodeAtom a).subst (fun x ↦ encodeTerm (θ x)) = encodeAtom (a.subst θ) := by
  simp only [encodeAtom, subst_foldl, List.map_ofFn, Atom.subst]
  congr 1
  exact congrArg List.ofFn (funext fun i => encodeTerm_subst θ (a.args i))

/-! #### Substitutions -/

private theorem term_subst_subst (t : L.Term ℕ) (θ σ : Substitution L) :
    (t.subst θ).subst σ = t.subst fun x ↦ (θ x).subst σ := by
  induction t with
  | var x => rfl
  | func f ts ih => simp only [Term.subst, ih]

private theorem term_subst_var (t : L.Term ℕ) : t.subst Term.var = t := by
  induction t with
  | var x => rfl
  | func f ts ih => simp only [Term.subst, ih]

private theorem term_subst_of_varFinset_eq_empty {t : L.Term ℕ} (ht : t.varFinset = ∅)
    (θ : Substitution L) : t.subst θ = t := by
  induction t with
  | var x => simp [Term.varFinset] at ht
  | func f ts ih =>
    have ht2 : (Finset.univ.biUnion fun i ↦ (ts i).varFinset) = ∅ := ht
    have ht' : ∀ i, (ts i).varFinset = ∅ := fun i => Finset.subset_empty.mp
      (ht2 ▸ Finset.subset_biUnion_of_mem (fun i ↦ (ts i).varFinset) (Finset.mem_univ i))
    simp only [Term.subst]
    exact congrArg _ (funext fun i => ih i (ht' i))

private theorem atom_subst_subst (a : Atom L) (θ σ : Substitution L) :
    (a.subst θ).subst σ = a.subst fun x ↦ (θ x).subst σ := by
  simp only [Atom.subst, term_subst_subst]

private theorem atom_subst_var (a : Atom L) : a.subst Term.var = a := by
  simp only [Atom.subst, term_subst_var]

private theorem atom_subst_of_vars_eq_empty {a : Atom L} (ha : a.vars = ∅) (θ : Substitution L) :
    a.subst θ = a := by
  have ha2 : (Finset.univ.biUnion fun i ↦ (a.args i).varFinset) = ∅ := ha
  have ha' : ∀ i, (a.args i).varFinset = ∅ := fun i => Finset.subset_empty.mp
    (ha2 ▸ Finset.subset_biUnion_of_mem (fun i ↦ (a.args i).varFinset) (Finset.mem_univ i))
  simp only [Atom.subst, term_subst_of_varFinset_eq_empty (ha' _)]

private theorem composedSubstitution_append (d : List (Step L)) (s : Step L) :
    composedSubstitution (d ++ [s]) = fun x ↦ (composedSubstitution d x).subst s.substitution := by
  simp [composedSubstitution, List.foldl_append]

private theorem terminal_append (Q₀ : Query L) (d : List (Step L)) (s : Step L) :
    terminal Q₀ (d ++ [s]) = s.after := by
  simp [terminal]

/-! #### Semantics -/

variable {M : Type w} [L.Structure M]

private theorem realize_atomFormula (a : Atom L) (v : ℕ → M) :
    (atomFormula a).Realize v ↔ Structure.RelMap a.predicate fun i ↦ (a.args i).realize v :=
  Formula.realize_rel

private theorem realize_atomFormula_subst (a : Atom L) (θ : Substitution L) (v : ℕ → M) :
    (atomFormula (a.subst θ)).Realize v ↔ (atomFormula a).Realize fun x ↦ (θ x).realize v := by
  simp only [realize_atomFormula, Atom.subst, Term.realize_subst]

private theorem realize_atomFormula_relabel (a : Atom L) (ρ : Equiv.Perm ℕ) (v : ℕ → M) :
    (atomFormula (a.relabel ρ)).Realize v ↔ (atomFormula a).Realize (v ∘ ρ) := by
  simp only [realize_atomFormula, Atom.relabel, Term.realize_relabel]

private theorem realize_clauseFormula (c : Clause L) (v : ℕ → M) :
    (clauseFormula c).Realize v ↔
      ((∀ b ∈ c.2, (atomFormula b).Realize v) → (atomFormula c.1).Realize v) := by
  obtain ⟨h, body⟩ := c
  simp only [clauseFormula]
  induction body with
  | nil => simp
  | cons b body ih =>
    simp only [List.map_cons, List.foldr_cons, Formula.realize_imp, ih, List.mem_cons,
      forall_eq_or_imp]
    tauto

/-- An atom holds in `M` under every assignment. -/
private def AtomValid (M : Type w) [L.Structure M] (a : Atom L) : Prop :=
  ∀ v : ℕ → M, (atomFormula a).Realize v

/-- Backward induction along an SLD derivation: if the last query, instantiated by `σ`, holds
in a model of the program, then so does the initial query, instantiated by the composed
substitution followed by `σ`. -/
private theorem derivation_sound {P : Set (Clause L)}
    (hP : ∀ c ∈ P, ∀ v : ℕ → M, (clauseFormula c).Realize v)
    {Q₀ : Query L} {d : List (Step L)} (hd : Derivation P Q₀ d) :
    ∀ σ : Substitution L, (∀ A ∈ terminal Q₀ d, AtomValid M (A.subst σ)) →
      ∀ A ∈ Q₀, AtomValid M (A.subst fun x ↦ (composedSubstitution d x).subst σ) := by
  induction hd with
  | nil =>
    intro σ h A hA
    exact h A hA
  | append s history linked step _ _ ih =>
    intro σ h A hA
    obtain ⟨hvar, -, -, hmgu, hafter⟩ := step
    rw [terminal_append, hafter] at h
    have hres : ∀ C ∈ s.before.take s.selected.val ++ s.input.2 ++
        s.before.drop (s.selected.val + 1), AtomValid M ((C.subst s.substitution).subst σ) :=
      fun C hC => h _ (List.mem_map_of_mem hC)
    have key : ∀ B ∈ s.before, AtomValid M (B.subst fun x ↦ (s.substitution x).subst σ) := by
      intro B hB
      rw [← atom_subst_subst]
      have hsplit : s.before = s.before.take s.selected.val ++
          s.before[s.selected] :: s.before.drop (s.selected.val + 1) := by
        rw [Fin.getElem_fin, List.getElem_cons_drop, List.take_append_drop]
      rw [hsplit, List.mem_append, List.mem_cons] at hB
      rcases hB with hB | rfl | hB
      · exact hres B (by simp [hB])
      · have hu := hmgu.1 _ (List.mem_singleton_self _)
        simp only [encodeAtom_subst] at hu
        rw [encodeAtom_injective hu, atom_subst_subst]
        obtain ⟨c, hc, ρ, hinput⟩ := hvar
        intro v
        rw [realize_atomFormula_subst, hinput, realize_atomFormula_relabel]
        refine (realize_clauseFormula c _).1 (hP c hc _) fun b hb => ?_
        rw [← realize_atomFormula_relabel, ← realize_atomFormula_subst, ← atom_subst_subst]
        have hmem : b.relabel ρ ∈ s.input.2 := by
          rw [hinput]
          exact List.mem_map_of_mem hb
        exact hres _ (List.mem_append_left _ (List.mem_append_right _ hmem)) v
      · exact hres B (by simp [hB])
    have := ih (fun x ↦ (s.substitution x).subst σ) (by rw [← linked]; exact key) A hA
    rw [composedSubstitution_append]
    simpa only [term_subst_subst] using this

/-! #### The Herbrand model -/

/-- The ground terms, as the domain of the Herbrand model of a program. -/
private def Herbrand (_P : Set (Clause L)) : Type u := L.Term Empty

/-- A ground term of the Herbrand domain, seen as a ground term. -/
private def Herbrand.raw {P : Set (Clause L)} (x : Herbrand P) : L.Term Empty := x

/-- A ground term of the Herbrand domain, seen as a term with variables in `ℕ`. -/
private def Herbrand.toTerm {P : Set (Clause L)} (x : Herbrand P) : L.Term ℕ :=
  Term.relabel Empty.elim (x : L.Term Empty)

/-- The Herbrand structure of a program: function symbols build terms, and a relation holds of
ground terms when the ground atom lies in the least Herbrand model. -/
private instance herbrandStructure (P : Set (Clause L)) : L.Structure (Herbrand P) where
  funMap f xs := (Term.func f xs : L.Term Empty)
  RelMap R xs := (⟨_, R, fun i ↦ Term.relabel Empty.elim (xs i : L.Term Empty)⟩ : Atom L) ∈
    leastModel (groundInstances P)

private theorem herbrand_realize (P : Set (Clause L)) (t : L.Term ℕ) (v : ℕ → Herbrand P) :
    Herbrand.toTerm (t.realize v) =
      t.subst fun x ↦ Herbrand.toTerm (v x) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    change Term.relabel Empty.elim
      (Term.func f fun i ↦ Herbrand.raw ((ts i).realize v)) = _
    simp only [Term.relabel, Term.subst]
    exact congrArg _ (funext fun i ↦ ih i)

private theorem herbrand_realize_atomFormula (P : Set (Clause L)) (a : Atom L)
    (v : ℕ → Herbrand P) :
    (atomFormula a).Realize v ↔
      a.subst (fun x ↦ Herbrand.toTerm (v x)) ∈
        leastModel (groundInstances P) := by
  rw [realize_atomFormula]
  change (⟨_, a.predicate, fun i ↦ Herbrand.toTerm ((a.args i).realize v)⟩ : Atom L) ∈
    leastModel (groundInstances P) ↔ _
  simp only [herbrand_realize, Atom.subst]

private theorem varFinset_relabel_empty (t : L.Term Empty) :
    (Term.relabel (Empty.elim : Empty → ℕ) t).varFinset = ∅ := by
  induction t with
  | var x => exact x.elim
  | func f ts ih =>
    ext x
    simp [Term.relabel, Term.varFinset, ih]

private theorem isModel_leastModel {α : Type*} (Pg : Set (DefiniteClause α)) :
    IsModel Pg (leastModel Pg) := by
  intro c hc hb
  simp only [leastModel, Set.mem_sInter]
  intro I hI
  exact hI c hc fun b hbm => Set.mem_sInter.mp (hb b hbm) I hI

private theorem herbrand_isModel (P : Set (Clause L)) :
    ∀ c ∈ P, ∀ v : ℕ → Herbrand P, (clauseFormula c).Realize v := by
  intro c hc v
  rw [realize_clauseFormula]
  intro hb
  rw [herbrand_realize_atomFormula]
  refine isModel_leastModel _ ⟨c.1.subst fun x ↦ Herbrand.toTerm (v x),
    c.2.map fun a ↦ a.subst fun x ↦ Herbrand.toTerm (v x)⟩
    ⟨c, hc, _, fun x ↦ varFinset_relabel_empty _, rfl, rfl⟩ ?_
  intro b hbm
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hbm
  exact (herbrand_realize_atomFormula P b' v).1 (hb b' hb')

end Soundness

/-- **Soundness of SLD resolution.** If a definite program `P` has an SLD refutation of the goal
`← Q₀` with computed instance `Q₀θ`, then every atom of `Q₀θ` is a logical consequence of `P`:
each atom holds, under every assignment of its variables, in every model of `P` with nonempty
domain. In particular, over a signature with at least one constant symbol, every ground atom with
an SLD refutation lies in the least Herbrand model `M_P`.

Sources: H. Strass (based on slides by M. Thielscher), *Correctness of SLD Resolution*, Lecture 4
of Foundations of Logic Programming, TU Dresden, 2026, Theorem 4.4,
`https://iccl.inf.tu-dresden.de/w/images/3/33/FLP2026-04.pdf`;
H. Strass (based on slides by M. Thielscher), *Least Herbrand Models*, Lecture 5 of Foundations
of Logic Programming, TU Dresden, 2026, Theorems 4.29 and 4.37,
`https://iccl.inf.tu-dresden.de/w/images/8/8b/FLP2026-05.pdf`;
J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987;
K. R. Apt, *From Logic Programming to Prolog*, Prentice Hall, 1997. -/
theorem sld_soundness (L : FirstOrder.Language.{u, v}) (P : Set (Clause L)) :
    (∀ (Q₀ : Query L) (d : List (Step L)), Successful P Q₀ d →
      ∀ (M : Type w) [L.Structure M] [Nonempty M],
        (∀ c ∈ P, ∀ v : ℕ → M, (clauseFormula c).Realize v) →
        ∀ A ∈ computedInstance Q₀ d, ∀ v : ℕ → M, (atomFormula A).Realize v)
    ∧ ∀ [Nonempty L.Constants] (A : Atom L), A.vars = ∅ →
      (∃ d : List (Step L), Successful P [A] d) → A ∈ leastModel (groundInstances P) := by
  refine ⟨?_, ?_⟩
  · intro Q₀ d hd M _ _ hP A hA v
    have hsound := derivation_sound hP hd.1 FirstOrder.Language.Term.var (by rw [hd.2]; simp)
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
    have h := hsound A₀ hA₀ v
    simpa only [term_subst_var] using h
  · intro _ A hA ⟨d, hd⟩
    have hne : Nonempty (Herbrand P) :=
      ⟨(FirstOrder.Language.Term.func (Classical.arbitrary L.Constants) Fin.elim0 :
        FirstOrder.Language.Term L Empty)⟩
    have hsound := derivation_sound (M := Herbrand P) (herbrand_isModel P) hd.1
      FirstOrder.Language.Term.var (by rw [hd.2]; simp) A (List.mem_singleton_self A)
      (fun _ ↦ Classical.arbitrary _)
    rw [atom_subst_of_vars_eq_empty hA, herbrand_realize_atomFormula,
      atom_subst_of_vars_eq_empty hA] at hsound
    exact hsound

end Cslib.LogicProgramming.SLD
