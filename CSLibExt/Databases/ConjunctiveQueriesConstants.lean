/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries

/-!
# Answer sets of conjunctive queries, and conjunctive queries with constants

This file extends `CSLibExt.Databases.ConjunctiveQueries` without changing it.

* `answers D Q`: the answer set of a constant-free conjunctive query on a database, the head
  tuples of the satisfying assignments. `contained_iff_answers_subset`: the assignment-level
  `Contained Q Q'` holds exactly when `answers D Q ⊆ answers D Q'` on every database.
* `WithConstants.Query`: conjunctive queries whose atoms and head may mention constants as well
  as variables. Constants are domain elements (natural numbers), and an assignment is extended
  to constants as the identity (`Term.eval`). `WithConstants.answers`,
  `WithConstants.Contained` and `WithConstants.contained_iff_answers_subset` are the same
  notions for this syntax.
* `WithConstants.Hom Q' Q h`: a homomorphism maps each variable of `Q'` to a term of `Q`, fixes
  every constant (`Term.subst`), maps the head of `Q'` onto the head of `Q` and every body atom
  of `Q'` to a body atom of `Q`.
* `WithConstants.contained_iff_mem_answers_canonDB`: the frozen-body criterion. Freeze every
  variable `v` of `Q` to the domain element `N + v`, for a bound `N` above every constant of
  `Q` and `Q'`; then `Q` is contained in `Q'` exactly when the frozen head of `Q` is an answer
  of `Q'` on the frozen body of `Q`.
* `WithConstants.contained_iff_hom`: the homomorphism theorem with constants.
* `WithConstants.ofCQ`: the embedding of constant-free queries, which preserves satisfaction,
  answers, containment and homomorphisms.

Assignments range over all of `ℕ`, not over the active domain of the database, and no safety
condition is imposed on queries.

## References

* A. K. Chandra and P. M. Merlin, *Optimal implementation of conjunctive queries in relational
  data bases*, Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC), 1977.
* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Chapter 4 and Section 6.2 (Theorem 6.2.3).
* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
  Data*, Theorem 15.4 and Corollary 15.6.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- The answer set of a constant-free conjunctive query `Q` on a database `D`: the head tuples
`Q.head.map σ` of the assignments `σ` that satisfy the body of `Q` in `D`. Assignments range
over all of `ℕ`; no safety condition is assumed, so the set may be infinite when a head
variable does not occur in the body. -/
def answers (D : DB) (Q : CQ) : Set (List ℕ) :=
  {t | ∃ σ : Assign, Satisfies D Q σ ∧ Q.head.map σ = t}

/-- Membership in the answer set of a constant-free query: `t ∈ answers D Q` holds exactly
when some assignment `σ`, ranging over all of `ℕ`, satisfies the body of `Q` in `D` and maps
the head to `t`, i.e. `∃ σ : Assign, Satisfies D Q σ ∧ Q.head.map σ = t`. -/
theorem mem_answers {D : DB} {Q : CQ} {t : List ℕ} :
    t ∈ answers D Q ↔ ∃ σ : Assign, Satisfies D Q σ ∧ Q.head.map σ = t := by
  exact Iff.rfl

/-- **Assignment-level containment is answer-set containment.** For constant-free conjunctive
queries `Q` and `Q'`, `Contained Q Q'` holds exactly when `answers D Q ⊆ answers D Q'` for
every database `D`. No hypothesis on the queries is needed. Assignments range over all of
`ℕ`, not over the active domain; no safety condition is assumed. -/
theorem contained_iff_answers_subset (Q Q' : CQ) :
    Contained Q Q' ↔ ∀ D : DB, answers D Q ⊆ answers D Q' := by
  constructor
  · rintro hC D t ⟨σ, hσ, rfl⟩
    obtain ⟨τ, hτ, hhead⟩ := hC D σ hσ
    exact ⟨τ, hτ, hhead⟩
  · intro hS D σ hσ
    exact hS D ⟨σ, hσ, rfl⟩

namespace WithConstants

/-- A term of a conjunctive query with constants: a variable `var v` or a constant `const c`.
Constants are domain elements, so both are indexed by `ℕ`; `var 3` and `const 3` are
different terms. -/
inductive Term where
  /-- The variable with index `v`. -/
  | var (v : ℕ)
  /-- The constant (domain element) `c`. -/
  | const (c : ℕ)
  deriving DecidableEq

/-- A conjunctive query with constants: a head tuple of terms and a body of atoms
`(relation, argument tuple)` whose arguments are terms. Variables and constants may both
occur in the head and in the body. -/
structure Query where
  /-- The head tuple. -/
  head : List Term
  /-- The body atoms, each a relation name with its argument terms. -/
  body : List (ℕ × List Term)

namespace Term

/-- The value of a term under an assignment `σ` of domain elements to variables: `σ v` for the
variable `var v`, and `c` for the constant `const c` (assignments are the identity on
constants). -/
def eval (σ : Assign) : Term → ℕ
  | var v => σ v
  | const c => c

/-- Substitution of terms for variables, extended by the identity on constants:
`subst h (var v) = h v` and `subst h (const c) = const c`. -/
def subst (h : ℕ → Term) : Term → Term
  | var v => h v
  | const c => const c

/-- The constants occurring in a term: `[c]` for `const c`, `[]` for a variable. -/
def consts : Term → List ℕ
  | var _ => []
  | const c => [c]

/-- Evaluating a substituted term is evaluating the term under the composed assignment
`v ↦ (h v).eval σ`. -/
theorem eval_subst (σ : Assign) (h : ℕ → Term) (t : Term) :
    (t.subst h).eval σ = t.eval (fun v => (h v).eval σ) := by
  cases t <;> rfl

end Term

/-- The constants occurring in a query, in its head and in its body atoms (with repetitions). -/
def Query.consts (Q : Query) : List ℕ :=
  Q.head.flatMap Term.consts ++ Q.body.flatMap (fun a => a.2.flatMap Term.consts)

/-- An assignment `σ` satisfies the body of `Q` in `D` when every body atom, with its terms
evaluated by `σ` (constants fixed), is a fact of `D`. Assignments range over all of `ℕ`, not
over the active domain; no safety condition is assumed. -/
def Satisfies (D : DB) (Q : Query) (σ : Assign) : Prop :=
  ∀ a ∈ Q.body, a.2.map (Term.eval σ) ∈ D a.1

/-- The answer set of a conjunctive query with constants `Q` on a database `D`: the evaluated
head tuples of the assignments that satisfy the body of `Q` in `D`. Assignments range over all
of `ℕ`; no safety condition is assumed. -/
def answers (D : DB) (Q : Query) : Set (List ℕ) :=
  {t | ∃ σ : Assign, Satisfies D Q σ ∧ Q.head.map (Term.eval σ) = t}

/-- Membership in the answer set with constants: `t ∈ answers D Q` holds exactly when some
assignment `σ`, ranging over all of `ℕ` with constants fixed, satisfies the body of `Q` in `D`
and maps the evaluated head to `t`: `∃ σ, Satisfies D Q σ ∧ Q.head.map (Term.eval σ) = t`. -/
theorem mem_answers {D : DB} {Q : Query} {t : List ℕ} :
    t ∈ answers D Q ↔ ∃ σ : Assign, Satisfies D Q σ ∧ Q.head.map (Term.eval σ) = t := by
  exact Iff.rfl

/-- Containment of conjunctive queries with constants, in assignment form: on every database,
every satisfying assignment of `Q` is matched by a satisfying assignment of `Q'` with the same
evaluated head tuple. Assignments range over all of `ℕ`, not over the active domain; no safety
condition is assumed. -/
def Contained (Q Q' : Query) : Prop :=
  ∀ (D : DB) (σ : Assign), Satisfies D Q σ →
    ∃ τ : Assign, Satisfies D Q' τ ∧ Q'.head.map (Term.eval τ) = Q.head.map (Term.eval σ)

/-- **Assignment-level containment is answer-set containment**, for queries with constants:
`Contained Q Q'` holds exactly when `answers D Q ⊆ answers D Q'` for every database `D`. No
hypothesis on the queries is needed. Assignments range over all of `ℕ`, not over the active
domain; no safety condition is assumed. -/
theorem contained_iff_answers_subset (Q Q' : Query) :
    Contained Q Q' ↔ ∀ D : DB, answers D Q ⊆ answers D Q' := by
  constructor
  · rintro hC D t ⟨σ, hσ, rfl⟩
    obtain ⟨τ, hτ, hhead⟩ := hC D σ hσ
    exact ⟨τ, hτ, hhead⟩
  · intro hS D σ hσ
    exact hS D ⟨σ, hσ, rfl⟩

/-- A homomorphism from `Q'` to `Q`: a map `h` from the variables of `Q'` to terms, extended by
the identity on constants (`Term.subst h`), that maps the head of `Q'` onto the head of `Q` and
every body atom of `Q'` to a body atom of `Q`. -/
def Hom (Q' Q : Query) (h : ℕ → Term) : Prop :=
  Q'.head.map (Term.subst h) = Q.head ∧
    ∀ a ∈ Q'.body, (a.1, a.2.map (Term.subst h)) ∈ Q.body

/-- The freezing assignment above `N`: the variable `v` takes the domain element `N + v`. When
`N` exceeds every constant in play, frozen variables are distinct from each other and from
those constants. -/
def freeze (N : ℕ) : Assign := fun v => N + v

/-- The canonical database of `Q` frozen above `N`: each body atom of `Q` becomes a fact, with
its variables replaced by their frozen values `N + v` and its constants kept. -/
def canonDB (N : ℕ) (Q : Query) : DB :=
  fun r => ((Q.body.filter (fun a => a.1 = r)).map
    (fun a => a.2.map (Term.eval (freeze N)))).toFinset

/-- The frozen assignment satisfies `Q` in its own canonical database, for every `N`. -/
theorem satisfies_canonDB (N : ℕ) (Q : Query) : Satisfies (canonDB N Q) Q (freeze N) := by
  intro a ha
  unfold canonDB
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨a, List.mem_filter.2 ⟨ha, by simp⟩, rfl⟩

/-- Reading back a homomorphism from an assignment `τ` on frozen values: a value `≥ N` is a
frozen variable, read back as the variable `τ v - N`; a value `< N` is a constant. -/
private def readBack (N : ℕ) (τ : Assign) : ℕ → Term :=
  fun v => if N ≤ τ v then .var (τ v - N) else .const (τ v)

/-- Reading back a single term: if `t'` evaluated by `τ` agrees with `t` evaluated by the
freezing assignment, and every constant of both terms is below `N`, then substituting the
read-back map in `t'` recovers `t`. -/
private theorem subst_readBack_of_eval_eq {N : ℕ} {τ : Assign} {t' t : Term} :
    (∀ c ∈ t'.consts, c < N) → (∀ c ∈ t.consts, c < N) →
    t'.eval τ = t.eval (freeze N) → t'.subst (readBack N τ) = t := by
  cases t' with
  | const c' =>
    cases t with
    | const c =>
      intro _ _ heq
      have heq' : c' = c := heq
      subst heq'
      rfl
    | var w =>
      intro hc' _ heq
      have hlt : c' < N := hc' c' (by simp [Term.consts])
      have heq' : c' = N + w := heq
      omega
  | var v =>
    cases t with
    | const c =>
      intro _ hc heq
      have hlt : c < N := hc c (by simp [Term.consts])
      have heq' : τ v = c := heq
      have hN : ¬ N ≤ τ v := by omega
      change (if N ≤ τ v then Term.var (τ v - N) else Term.const (τ v)) = Term.const c
      rw [ite_eq_right hN, heq']
    | var w =>
      intro _ _ heq
      have heq' : τ v = N + w := heq
      have hN : N ≤ τ v := by omega
      change (if N ≤ τ v then Term.var (τ v - N) else Term.const (τ v)) = Term.var w
      rw [ite_eq_left hN]
      congr 1
      omega

/-- Reading back a list of terms: if the evaluations agree pointwise and every constant of both
lists is below `N`, then substituting the read-back map recovers the frozen list. -/
private theorem map_subst_readBack_of_map_eval_eq {N : ℕ} {τ : Assign} :
    ∀ (l' l : List Term),
    (∀ c ∈ l'.flatMap Term.consts, c < N) →
    (∀ c ∈ l.flatMap Term.consts, c < N) →
    l'.map (Term.eval τ) = l.map (Term.eval (freeze N)) →
    l'.map (Term.subst (readBack N τ)) = l := by
  intro l'
  induction l' with
  | nil =>
    intro l
    cases l with
    | nil => intro _ _ _; rfl
    | cons _ _ => intro _ _ heq; simp at heq
  | cons t' l' ih =>
    intro l
    cases l with
    | nil => intro _ _ heq; simp at heq
    | cons t l =>
      intro hc' hc heq
      simp only [List.map_cons] at heq ⊢
      obtain ⟨hhead, htail⟩ := List.cons_eq_cons.mp heq
      have h1 : ∀ c ∈ t'.consts, c < N := fun c hc0 =>
        hc' c (by rw [List.flatMap_cons]; exact List.mem_append_left _ hc0)
      have h2 : ∀ c ∈ t.consts, c < N := fun c hc0 =>
        hc c (by rw [List.flatMap_cons]; exact List.mem_append_left _ hc0)
      have h3 : ∀ c ∈ l'.flatMap Term.consts, c < N := fun c hc0 =>
        hc' c (by rw [List.flatMap_cons]; exact List.mem_append_right _ hc0)
      have h4 : ∀ c ∈ l.flatMap Term.consts, c < N := fun c hc0 =>
        hc c (by rw [List.flatMap_cons]; exact List.mem_append_right _ hc0)
      have e1 : t'.subst (readBack N τ) = t := subst_readBack_of_eval_eq h1 h2 hhead
      have e2 : l'.map (Term.subst (readBack N τ)) = l := ih l h3 h4 htail
      rw [e1, e2]

/-- The constants of the head occur in the query. -/
private theorem mem_consts_of_mem_head (Q : Query) (c : ℕ)
    (h : c ∈ Q.head.flatMap Term.consts) : c ∈ Q.consts := by
  unfold Query.consts
  exact List.mem_append_left _ h

/-- The constants of a body atom occur in the query. -/
private theorem mem_consts_of_mem_body (Q : Query) (a : ℕ × List Term) (c : ℕ)
    (ha : a ∈ Q.body) (h : c ∈ a.2.flatMap Term.consts) : c ∈ Q.consts := by
  unfold Query.consts
  apply List.mem_append_right
  rw [List.mem_flatMap]
  exact ⟨a, ha, h⟩

/-- A constant of the first query is below the freezing bound. -/
private theorem const_lt_of_mem_left {Q Q' : Query} {N c : ℕ}
    (hN : ∀ c ∈ Q.consts ++ Q'.consts, c < N) (h : c ∈ Q.consts) : c < N :=
  hN c (List.mem_append_left _ h)

/-- A constant of the second query is below the freezing bound. -/
private theorem const_lt_of_mem_right {Q Q' : Query} {N c : ℕ}
    (hN : ∀ c ∈ Q.consts ++ Q'.consts, c < N) (h : c ∈ Q'.consts) : c < N :=
  hN c (List.mem_append_right _ h)

/-- A homomorphism yields containment, via `τ v := (h v).eval σ`. -/
private theorem contained_of_hom {Q Q' : Query} {h : ℕ → Term} (hh : Hom Q' Q h) :
    Contained Q Q' := by
  intro D σ hσ
  have heq : Term.eval σ ∘ Term.subst h = Term.eval fun v => (h v).eval σ :=
    funext fun t => Term.eval_subst σ h t
  refine ⟨fun v => (h v).eval σ, ?_, ?_⟩
  · intro a ha
    have hmem := hσ _ (hh.2 a ha)
    simpa [List.map_map, heq] using hmem
  · rw [← hh.1, List.map_map, heq]

/-- Reading back a homomorphism from a frozen-body answer: the assignment `τ` on frozen values
determines `readBack N τ`, which maps the head and every body atom of `Q'` into `Q`. -/
private theorem hom_of_mem_answers_canonDB {Q Q' : Query} {N : ℕ} {τ : Assign}
    (hN : ∀ c ∈ Q.consts ++ Q'.consts, c < N)
    (hτ : Satisfies (canonDB N Q) Q' τ)
    (hhead : Q'.head.map (Term.eval τ) = Q.head.map (Term.eval (freeze N))) :
    Hom Q' Q (readBack N τ) := by
  constructor
  · exact map_subst_readBack_of_map_eval_eq Q'.head Q.head
      (fun c hc0 => const_lt_of_mem_right hN (mem_consts_of_mem_head Q' c hc0))
      (fun c hc0 => const_lt_of_mem_left hN (mem_consts_of_mem_head Q c hc0))
      hhead
  · intro a ha
    have hmem := hτ a ha
    unfold canonDB at hmem
    rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨b, hbmem, hb2⟩ := hmem
    rw [List.mem_filter] at hbmem
    obtain ⟨hbQ, hbeq⟩ := hbmem
    have hbeq' : b.1 = a.1 := of_decide_eq_true hbeq
    have hb2' : b.2.map (Term.eval (freeze N)) = a.2.map (Term.eval τ) := hb2
    have hmap : a.2.map (Term.subst (readBack N τ)) = b.2 :=
      map_subst_readBack_of_map_eval_eq a.2 b.2
        (fun c hc0 => const_lt_of_mem_right hN (mem_consts_of_mem_body Q' a c ha hc0))
        (fun c hc0 => const_lt_of_mem_left hN (mem_consts_of_mem_body Q b c hbQ hc0))
        hb2'.symm
    have heq : (a.1, a.2.map (Term.subst (readBack N τ))) = b :=
      Prod.ext_iff.mpr ⟨hbeq'.symm, hmap⟩
    rw [heq]
    exact hbQ

/-- A member of a list of naturals is at most the list's sum. -/
private theorem le_sum_of_mem {l : List ℕ} {c : ℕ} (h : c ∈ l) : c ≤ l.sum := by
  revert h
  induction l with
  | nil => intro h; simp at h
  | cons b as ih =>
    intro h
    simp only [List.sum_cons]
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have hle := ih h
      omega

/-- **Frozen-body criterion.** Let `N` exceed every constant of `Q` and of `Q'`. Then `Q` is
contained in `Q'` exactly when the frozen head of `Q` is an answer of `Q'` on the canonical
database of `Q` frozen above `N`. The bound is needed: a constant of `Q'` equal to a frozen
value could create a spurious answer. Assignments range over all of `ℕ`, not over the active
domain; no safety condition is assumed. -/
theorem contained_iff_mem_answers_canonDB (Q Q' : Query) (N : ℕ)
    (hN : ∀ c ∈ Q.consts ++ Q'.consts, c < N) :
    Contained Q Q' ↔ Q.head.map (Term.eval (freeze N)) ∈ answers (canonDB N Q) Q' := by
  constructor
  · intro hC
    obtain ⟨τ, hτ, hhead⟩ := hC (canonDB N Q) (freeze N) (satisfies_canonDB N Q)
    exact ⟨τ, hτ, hhead⟩
  · intro hmem
    rw [mem_answers] at hmem
    obtain ⟨τ, hτ, hhead⟩ := hmem
    exact contained_of_hom (hom_of_mem_answers_canonDB hN hτ hhead)

/-- **Homomorphism theorem with constants** (Chandra and Merlin). A conjunctive query with
constants `Q` is contained in `Q'` exactly when some homomorphism, fixing every constant, maps
`Q'` to `Q` (head onto head). No hypothesis on the queries is needed: finitely many constants
occur in `Q` and `Q'`, so a freezing bound always exists. Assignments range over all of `ℕ`,
not over the active domain; no safety condition is assumed. -/
theorem contained_iff_hom (Q Q' : Query) : Contained Q Q' ↔ ∃ h, Hom Q' Q h := by
  constructor
  · intro hC
    have hN : ∀ c ∈ Q.consts ++ Q'.consts, c < (Q.consts ++ Q'.consts).sum + 1 := by
      intro c hc
      have hle := le_sum_of_mem hc
      omega
    have hmem := (contained_iff_mem_answers_canonDB Q Q' _ hN).mp hC
    rw [mem_answers] at hmem
    obtain ⟨τ, hτ, hhead⟩ := hmem
    refine ⟨_, hom_of_mem_answers_canonDB hN hτ hhead⟩
  · rintro ⟨_, hh⟩
    exact contained_of_hom hh

/-- The embedding of a constant-free conjunctive query: every variable `v` becomes `var v`. -/
def ofCQ (Q : CQ) : Query :=
  ⟨Q.head.map Term.var, Q.body.map fun a => (a.1, a.2.map Term.var)⟩

/-- The embedding preserves satisfaction: for every database `D`, constant-free query `Q`
and assignment `σ` ranging over all of `ℕ`, `Satisfies D (ofCQ Q) σ` holds exactly when
`ConjunctiveQueries.Satisfies D Q σ` holds. -/
theorem satisfies_ofCQ (D : DB) (Q : CQ) (σ : Assign) :
    Satisfies D (ofCQ Q) σ ↔ ConjunctiveQueries.Satisfies D Q σ := by
  have hmap : ∀ l : List ℕ, (l.map Term.var).map (Term.eval σ) = l.map σ := by
    intro l
    simp [List.map_map, Function.comp_def, Term.eval]
  have hbody : (ofCQ Q).body = Q.body.map fun a => (a.1, a.2.map Term.var) := rfl
  unfold Satisfies ConjunctiveQueries.Satisfies
  rw [hbody]
  constructor
  · intro h a ha
    have hmem := h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hmem' : (a.2.map Term.var).map (Term.eval σ) ∈ D a.1 := hmem
    rw [hmap] at hmem'
    exact hmem'
  · intro h a ha
    rw [List.mem_map] at ha
    obtain ⟨b, hbQ, rfl⟩ := ha
    change (b.2.map Term.var).map (Term.eval σ) ∈ D b.1
    rw [hmap]
    exact h b hbQ

/-- The embedding preserves answer sets: for every database `D` and constant-free query
`Q`, `answers D (ofCQ Q) = ConjunctiveQueries.answers D Q` as sets of head tuples. Both answer
sets quantify over assignments ranging over all of `ℕ`. -/
theorem answers_ofCQ (D : DB) (Q : CQ) :
    answers D (ofCQ Q) = ConjunctiveQueries.answers D Q := by
  ext t
  simp only [answers, ConjunctiveQueries.answers, Set.mem_ofPred_eq, satisfies_ofCQ]
  simp [ofCQ, List.map_map, Function.comp_def, Term.eval]

/-- The embedding preserves and reflects containment: for constant-free queries `Q` and
`Q'`, `Contained (ofCQ Q) (ofCQ Q')` holds exactly when `ConjunctiveQueries.Contained Q Q'`
holds. Both notions quantify over assignments ranging over all of `ℕ` (constants fixed on the
embedded side). -/
theorem contained_ofCQ_iff (Q Q' : CQ) :
    Contained (ofCQ Q) (ofCQ Q') ↔ ConjunctiveQueries.Contained Q Q' := by
  rw [contained_iff_answers_subset, ConjunctiveQueries.contained_iff_answers_subset]
  simp only [answers_ofCQ]

/-- A variable-to-variable map `h` is a homomorphism of the embedded queries exactly when it is a
homomorphism of the constant-free queries. -/
theorem hom_ofCQ_iff (Q' Q : CQ) (h : ℕ → ℕ) :
    Hom (ofCQ Q') (ofCQ Q) (Term.var ∘ h) ↔ ConjunctiveQueries.Hom Q' Q h := by
  have hsubst : ∀ v : ℕ, (Term.var v).subst (Term.var ∘ h) = Term.var (h v) :=
    fun v => rfl
  have hcomp : ∀ l : List ℕ,
      (l.map Term.var).map (Term.subst (Term.var ∘ h)) = (l.map h).map Term.var := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih => simp only [List.map_cons, ih, hsubst]
  have hinj : Function.Injective Term.var := fun _ _ hvar => Term.var.inj hvar
  have hmap_inj : Function.Injective (List.map Term.var) :=
    List.map_injective_iff.2 hinj
  have hatom_inj :
      Function.Injective (fun b : ℕ × List ℕ => (b.1, b.2.map Term.var)) := by
    intro b c hbc
    have hbc' : (b.1, b.2.map Term.var) = (c.1, c.2.map Term.var) := hbc
    simp only [Prod.mk.injEq] at hbc'
    obtain ⟨h1, h2⟩ := hbc'
    exact Prod.ext h1 (hmap_inj h2)
  have hhead' : (ofCQ Q').head = Q'.head.map Term.var := rfl
  have hhead : (ofCQ Q).head = Q.head.map Term.var := rfl
  have hbod' : (ofCQ Q').body = Q'.body.map fun b => (b.1, b.2.map Term.var) := rfl
  have hbod : (ofCQ Q).body = Q.body.map fun b => (b.1, b.2.map Term.var) := rfl
  have hhead_iff : (ofCQ Q').head.map (Term.subst (Term.var ∘ h)) = (ofCQ Q).head ↔
      Q'.head.map h = Q.head := by
    rw [hhead', hhead, hcomp]
    exact hmap_inj.eq_iff
  have hbody_iff :
      (∀ a ∈ (ofCQ Q').body, (a.1, a.2.map (Term.subst (Term.var ∘ h))) ∈ (ofCQ Q).body) ↔
      (∀ a ∈ Q'.body, (a.1, a.2.map h) ∈ Q.body) := by
    rw [hbod', hbod]
    constructor
    · intro H a ha
      have hmem := H _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have h1 : ((fun b => (b.1, b.2.map Term.var)) a).1 = a.1 := rfl
      have h2 : ((fun b => (b.1, b.2.map Term.var)) a).2 = a.2.map Term.var := rfl
      rw [h1, h2, hcomp] at hmem
      have h3 : (a.1, (a.2.map h).map Term.var)
          = (fun b => (b.1, b.2.map Term.var)) (a.1, a.2.map h) := rfl
      rw [h3] at hmem
      exact (List.mem_map_of_injective hatom_inj).mp hmem
    · intro H a ha
      rw [List.mem_map] at ha
      obtain ⟨b, hbQ, rfl⟩ := ha
      have h1 : ((fun b => (b.1, b.2.map Term.var)) b).1 = b.1 := rfl
      have h2 : ((fun b => (b.1, b.2.map Term.var)) b).2 = b.2.map Term.var := rfl
      rw [h1, h2, hcomp]
      have h3 : (b.1, (b.2.map h).map Term.var)
          = (fun b => (b.1, b.2.map Term.var)) (b.1, b.2.map h) := rfl
      rw [h3]
      exact List.mem_map.mpr ⟨_, H b hbQ, rfl⟩
  unfold Hom ConjunctiveQueries.Hom
  exact and_congr hhead_iff hbody_iff

end WithConstants

end Cslib.Databases.ConjunctiveQueries
