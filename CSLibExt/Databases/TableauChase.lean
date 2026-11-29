/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.MultivaluedDependencies

/-!
# Tableau queries and the chase for functional and join dependencies

Relations are those of `RelationalAlgebra` (finite sets of tuples `A → Option D`), functional
dependencies are `FD` from `FunctionalDependencies`, join dependencies are `JD` from
`MultivaluedDependencies`, and joins of projections are `joinProjections` from `NormalForms`.

* `TableauQuery`: a tableau query `(T, t)` over attributes `A` with variables in `V`, without
  constants: the tableau `T` is a finite set of free tuples `A → V` and the summary `t` maps
  each output attribute to its variable. `TableauQuery.IsDistinguished` marks the variables
  occurring in the summary.
* `TableauQuery.answers`: the answers of a tableau query on a relation, via the valuations
  mapping every tableau row into the relation (`TableauQuery.valuate`).
* `TableauQuery.Satisfies`: the tableau, read as a relation over its variables, satisfies the
  finite sets `F` of functional and `J` of join dependencies.
* `ChaseStep`: one chase step for `F` and `J`: the fd rule identifies the two variables of a
  violating pair, keeping the smaller one for a linear order on variables
  (`TableauQuery.subst`, `TableauQuery.map`); the jd rule adds a free tuple covered by the
  tableau on every scheme.
* `IsTerminal`: no chase step applies. `isTerminal_iff_satisfies` says a tableau query is
  terminal exactly when its tableau satisfies `F` and `J`, strengthening Lemma 8.4.3 to an
  equivalence.
* `chaseStep_wellFounded`, `not_exists_infinite_chasingSequence`, `exists_terminal`: the
  chase terminates, so every chasing sequence is finite and extends to a terminal one.
* `ChaseStep.answers_eq`, `answers_eq_of_reflTransGen`: soundness, as equality of answers on
  every relation over the schema satisfying the dependencies.

The "jd over R" hypothesis is `j.IsOver Finset.univ`: it is needed for termination and the
terminal characterization, not for soundness. The related atom-set chase is
`CSLibExt/Databases/FunctionalDependencyChase.lean`.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 8.4 (tableau queries without constants, the fd and jd rules, Proposition 8.4.2,
  Lemma 8.4.3 and Lemma 8.4.4). The Lean definitions and proofs are original.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Databases.TableauChase

/-! ### Tableau queries -/

/-- **Tableau query.** A tableau query over the attribute type `A` (the relation schema is all
of `A`) with variables in `V` is a pair `(T, t)`: the tableau `T`, a finite set of free tuples
assigning a variable to every attribute, and the summary `t`, a free tuple defined exactly on
the output attributes. There are no constants. -/
structure TableauQuery (A V : Type*) where
  /-- The tableau `T`: a finite set of free tuples `A → V`. -/
  rows : Finset (A → V)
  /-- The summary `t`: the variable of each output attribute, `none` elsewhere. -/
  summary : A → Option V

namespace TableauQuery

variable {A V D : Type*}

/-- **Distinguished variables.** A variable `x` is distinguished in the tableau query `q` when it
occurs in the summary of `q`; every other variable is nondistinguished. -/
def IsDistinguished (q : TableauQuery A V) (x : V) : Prop :=
  ∃ a, q.summary a = some x

/-- **Image of a free tuple under a valuation.** For a valuation `ν : V → D` of variables and a
free tuple `u : A → V`, the tuple defined on every attribute `a` with value `ν (u a)`. -/
def valuate (ν : V → D) (u : A → V) : Tuple A D :=
  fun a => some (ν (u a))

/-- **Answers of a tableau query.** On a relation `r` (a finite set of tuples `A → Option D`),
the answers of `q` are the images `a ↦ Option.map ν (q.summary a)` of the summary under the
valuations `ν : V → D` that map every free tuple of the tableau into `r`. -/
def answers (q : TableauQuery A V) (r : Finset (Tuple A D)) : Set (Tuple A D) :=
  {s | ∃ ν : V → D, (∀ u ∈ q.rows, valuate ν u ∈ r) ∧ s = fun a => (q.summary a).map ν}

/-- **A tableau satisfies dependencies.** For a finite attribute type `A` with decidable
equality and variables `V` with decidable equality, the tableau of `q`, read as a relation whose
values are its variables, satisfies the finite sets `F` of functional and `J` of join
dependencies: every `f ∈ F` holds in the set of free tuples of `q`, and every `j ∈ J` holds in
the relation `{valuate id u | u ∈ q.rows}`. -/
def Satisfies [Fintype A] [DecidableEq A] [DecidableEq V] (F : Finset (FD A))
    (J : Finset (JD A)) (q : TableauQuery A V) : Prop :=
  (∀ f ∈ F, f.HoldsIn (↑q.rows : Set (A → V))) ∧
    ∀ j ∈ J, j.HoldsIn (q.rows.image (valuate (id : V → V)))

/-- **Identifying two variables.** For variables `y x : V` with decidable equality, the
substitution sending `y` to `x` and fixing every other variable. -/
def subst [DecidableEq V] (y x : V) (z : V) : V :=
  if z = y then x else z

/-- **Applying a substitution to a tableau query.** For a finite attribute type `A`, variables
with decidable equality and a map `θ : V → V`, apply `θ` to every entry of every free tuple of
the tableau of `q` (discarding duplicates) and to every defined entry of its summary. -/
def map [Fintype A] [DecidableEq V] (θ : V → V) (q : TableauQuery A V) : TableauQuery A V :=
  ⟨q.rows.image (fun u => θ ∘ u), fun a => (q.summary a).map θ⟩

/-- **Distinguished variables survive substitution.** For a finite attribute type `A`, variables
with decidable equality and any map `θ : V → V`, if the variable `x` is distinguished in `q`,
then `θ x` is distinguished in `q.map θ`. -/
theorem IsDistinguished.map [Fintype A] [DecidableEq V] {q : TableauQuery A V} {x : V}
    (θ : V → V) (h : q.IsDistinguished x) : (q.map θ).IsDistinguished (θ x) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by simp [TableauQuery.map, ha]⟩

end TableauQuery

open TableauQuery

/-! ### Chase rules -/

/-- **One chase step.** Over a finite attribute type `A`, with variables in a linearly ordered
type `V`, a finite set `F` of functional dependencies and a finite set `J` of join dependencies.

* fd rule: for `f ∈ F`, an attribute `a ∈ f.rhs` and free tuples `u, v` of the tableau that
  agree on `f.lhs` and differ at `a`, replace the larger of `u a, v a` by the smaller throughout
  the tableau and the summary.
* jd rule: for `j ∈ J` and a free tuple `u` not in the tableau such that every scheme `X` of `j`
  has a free tuple of the tableau agreeing with `u` on `X`, add `u` to the tableau. -/
inductive ChaseStep {A V : Type*} [Fintype A] [LinearOrder V] (F : Finset (FD A))
    (J : Finset (JD A)) : TableauQuery A V → TableauQuery A V → Prop
  /-- The fd rule: the step names two rows `u, v ∈ q.rows` agreeing on the left side
  `f.lhs` with `u a ≠ v a` for `f ∈ F` and `a ∈ f.rhs`, and identifies the larger of
  `u a, v a` with the smaller throughout the tableau and the summary. -/
  | fd {q : TableauQuery A V} {f : FD A} {a : A} {u v : A → V} :
      f ∈ F → a ∈ f.rhs → u ∈ q.rows → v ∈ q.rows → (∀ b ∈ f.lhs, u b = v b) → u a ≠ v a →
      ChaseStep F J q (q.map (subst (max (u a) (v a)) (min (u a) (v a))))
  /-- The jd rule: for `j ∈ J` and a free tuple `u` outside the tableau covered by its rows
  on every scheme of `j`, add `u` to the tableau, leaving the summary unchanged. -/
  | jd {q : TableauQuery A V} {j : JD A} {u : A → V} :
      j ∈ J → u ∉ q.rows → (∀ X ∈ j.schemes, ∃ w ∈ q.rows, ∀ b ∈ X, w b = u b) →
      ChaseStep F J q ⟨insert u q.rows, q.summary⟩

/-- **Terminal tableau query.** Over a finite attribute type `A` with linearly ordered variables,
the tableau query `q` is terminal for the finite sets `F` of functional and `J` of join
dependencies when no chase step applies to it. -/
def IsTerminal {A V : Type*} [Fintype A] [LinearOrder V] (F : Finset (FD A))
    (J : Finset (JD A)) (q : TableauQuery A V) : Prop :=
  ∀ q', ¬ ChaseStep F J q q'

variable {A V D : Type*} [Fintype A] [DecidableEq A] [LinearOrder V]
  {F : Finset (FD A)} {J : Finset (JD A)}

/-! ### Terminal results -/

/-- **Terminal means satisfied.** Over a finite attribute type `A` with decidable equality and
linearly ordered variables, if every join dependency of `J` is over the schema `A`
(`j.IsOver Finset.univ`), then a tableau query is terminal for `F` and `J` exactly when its
tableau, read as a relation, satisfies `F` and `J`. -/
theorem isTerminal_iff_satisfies (hJ : ∀ j ∈ J, j.IsOver Finset.univ) (q : TableauQuery A V) :
    IsTerminal F J q ↔ q.Satisfies F J := by
  have hinj : Function.Injective (TableauQuery.valuate (A := A) (id : V → V)) := by
    intro u v huv
    funext b
    have h := congrFun huv b
    simpa [TableauQuery.valuate] using h
  have hIm : IsOver (Finset.univ : Finset A)
      (q.rows.image (TableauQuery.valuate (id : V → V))) := by
    intro t ht
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ht
    intro b
    simp [TableauQuery.valuate]
  constructor
  · intro hterm
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [FD.holdsIn_iff_not_exists_violation]
      rintro ⟨t, ht, u, hu, a, ha, hagree, hne⟩
      rw [Finset.mem_coe] at ht hu
      exact hterm _ (ChaseStep.fd hf ha ht hu hagree hne)
    · intro j hj
      have hSU : schemaUnion j.schemes = Finset.univ := hJ j hj
      ext t
      rw [mem_joinProjections hIm j.schemes (fun S _ => Finset.subset_univ _)]
      constructor
      · rintro ⟨ht, hall⟩
        rw [hSU] at ht
        have htb : ∀ b, ∃ x, t b = some x :=
          fun b => Option.isSome_iff_exists.mp ((ht b).2 (Finset.mem_univ b))
        choose u hu using htb
        have htu : t = TableauQuery.valuate id u := by
          funext b
          simp [TableauQuery.valuate, hu b]
        by_cases hmem : u ∈ q.rows
        · rw [htu]
          exact Finset.mem_image_of_mem _ hmem
        · exfalso
          apply hterm
          refine ChaseStep.jd hj hmem ?_
          intro X hX
          have hXr := hall X hX
          have hXr' : t.restrict X ∈
              (q.rows.image (TableauQuery.valuate id)).image (Tuple.restrict X) := hXr
          obtain ⟨s, hs, hseq⟩ := Finset.mem_image.mp hXr'
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
          refine ⟨w, hw, ?_⟩
          intro b hb
          have hbb := congrFun hseq b
          simp only [Tuple.restrict_apply, hb, ↓reduceIte] at hbb
          rw [hu b] at hbb
          simpa [TableauQuery.valuate] using hbb
      · intro htmem
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp htmem
        refine ⟨?_, ?_⟩
        · rw [hSU]
          intro b
          simp [TableauQuery.valuate]
        · intro X hX
          have hmem : TableauQuery.valuate id w ∈
              q.rows.image (TableauQuery.valuate id) :=
            Finset.mem_image_of_mem _ hw
          exact Finset.mem_image_of_mem _ hmem
  · rintro ⟨hF', hJ'⟩ q' hstep
    cases hstep with
    | @fd f a u v hf ha hu hv hag hne =>
      have h := hF' f hf
      rw [← Finset.mem_coe] at hu hv
      exact hne (h u hu v hv hag a ha)
    | @jd j u hj hu hcov =>
      have hJd : joinProjections j.schemes (q.rows.image (TableauQuery.valuate id)) =
          q.rows.image (TableauQuery.valuate id) := hJ' j hj
      have hmem : TableauQuery.valuate id u ∈
          joinProjections j.schemes (q.rows.image (TableauQuery.valuate id)) := by
        rw [mem_joinProjections hIm j.schemes (fun S _ => Finset.subset_univ _)]
        refine ⟨?_, ?_⟩
        · have hSU : schemaUnion j.schemes = Finset.univ := hJ j hj
          rw [hSU]
          intro b
          simp [TableauQuery.valuate]
        · intro X hX
          obtain ⟨w, hw, hag⟩ := hcov X hX
          have heq : (TableauQuery.valuate id u).restrict X =
              (TableauQuery.valuate id w).restrict X := by
            funext b
            by_cases hb : b ∈ X
            · simp [Tuple.restrict_apply, hb, TableauQuery.valuate, hag b hb]
            · simp [Tuple.restrict_apply, hb]
          rw [heq]
          have hmem' : TableauQuery.valuate id w ∈
              q.rows.image (TableauQuery.valuate id) :=
            Finset.mem_image_of_mem _ hw
          exact Finset.mem_image_of_mem _ hmem'
      rw [hJd] at hmem
      obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp hmem
      have heq : w = u := hinj hwu
      subst heq
      exact hu hw

/-! ### Termination -/

private def vars (q : TableauQuery A V) : Finset V :=
  q.rows.biUnion (fun u => Finset.univ.image u)

private def meas (q : TableauQuery A V) : ℕ × ℕ :=
  ((vars q).card, (Fintype.piFinset fun _ : A => vars q).card - q.rows.card)

omit [Fintype A] in
private theorem mem_schemaUnion_of_mem {l : List (Finset A)} {b : A} (h : b ∈ schemaUnion l) :
    ∃ X ∈ l, b ∈ X := by
  revert h
  induction l with
  | nil =>
    intro h
    simp [schemaUnion, List.foldr_nil] at h
  | cons S l ih =>
    intro h
    simp only [schemaUnion, List.foldr_cons, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨S, List.mem_cons_self, h⟩
    · obtain ⟨X, hX, hbX⟩ := ih h
      exact ⟨X, List.mem_cons_of_mem _ hX, hbX⟩

/-- **The chase terminates.** Over a finite attribute type `A` with decidable equality and
linearly ordered variables, if every join dependency of `J` is over the schema `A`
(`j.IsOver Finset.univ`), the converse of the chase step relation for `F` and `J` is well
founded: no tableau query starts an infinite chasing sequence. -/
theorem chaseStep_wellFounded (hJ : ∀ j ∈ J, j.IsOver Finset.univ) :
    WellFounded (fun q' q : TableauQuery A V => ChaseStep F J q q') := by
  apply Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) meas)
  · intro q' q h
    cases h with
    | @fd f a u v hf ha hu hv hag hne =>
      set θ : V → V :=
        TableauQuery.subst (max (u a) (v a)) (min (u a) (v a)) with hθ
      have hmem_of : ∀ w ∈ q.rows, ∀ b, w b ∈ vars q := fun w hw b =>
        Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
      have hxy : min (u a) (v a) ≠ max (u a) (v a) := by
        by_cases hle : u a ≤ v a
        · rw [min_eq_left hle, max_eq_right hle]
          exact hne
        · have hle' : v a ≤ u a := le_of_not_ge hle
          rw [min_eq_right hle', max_eq_left hle']
          exact Ne.symm hne
      have hy : max (u a) (v a) ∈ vars q := by
        rcases le_total (u a) (v a) with hle | hle
        · rw [max_eq_right hle]
          exact hmem_of v hv a
        · rw [max_eq_left hle]
          exact hmem_of u hu a
      have hsub : vars (q.map θ) ⊆ (vars q).erase (max (u a) (v a)) := by
        intro z hz
        obtain ⟨u', hu', hzu'⟩ := Finset.mem_biUnion.mp hz
        have hu'' : u' ∈ q.rows.image (fun u₀ => θ ∘ u₀) := hu'
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu''
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hzu'
        simp only [Function.comp_apply, Finset.mem_erase]
        by_cases hzb : u₀ b = max (u a) (v a)
        · have hmin_mem : min (u a) (v a) ∈ vars q := by
            rcases le_total (u a) (v a) with hle | hle
            · rw [min_eq_left hle]
              exact hmem_of u hu a
            · rw [min_eq_right hle]
              exact hmem_of v hv a
          have hθb : θ (u₀ b) = min (u a) (v a) := by simp [hθ, TableauQuery.subst, hzb]
          rw [hθb]
          exact ⟨hxy, hmin_mem⟩
        · have hθb : θ (u₀ b) = u₀ b := by simp [hθ, TableauQuery.subst, hzb]
          rw [hθb]
          exact ⟨hzb, hmem_of u₀ hu₀ b⟩
      have hcard : (vars (q.map θ)).card < (vars q).card :=
        lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hy)
      have h1 : meas (q.map θ) = ((vars (q.map θ)).card,
          (Fintype.piFinset fun _ : A => vars (q.map θ)).card - (q.map θ).rows.card) := rfl
      have h2 : meas q = ((vars q).card,
          (Fintype.piFinset fun _ : A => vars q).card - q.rows.card) := rfl
      change Prod.Lex (· < ·) (· < ·) (meas (q.map θ)) (meas q)
      rw [h1, h2]
      exact Prod.Lex.left _ _ hcard
    | @jd j u hj hu hcov =>
      have hsub : Finset.univ.image u ⊆ vars q := by
        intro z hz
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
        have hSU : schemaUnion j.schemes = Finset.univ := hJ j hj
        have hb : b ∈ schemaUnion j.schemes := by
          rw [hSU]
          exact Finset.mem_univ b
        obtain ⟨X, hXl, hbX⟩ := mem_schemaUnion_of_mem hb
        obtain ⟨w, hw, hag⟩ := hcov X hXl
        have hwb : w b ∈ Finset.univ.image w :=
          Finset.mem_image_of_mem _ (Finset.mem_univ b)
        rw [hag b hbX] at hwb
        exact Finset.mem_biUnion.mpr ⟨w, hw, hwb⟩
      have hV : vars ⟨insert u q.rows, q.summary⟩ = vars q := by
        simp only [vars, Finset.biUnion_insert]
        apply le_antisymm
        · rw [Finset.union_subset_iff]
          refine ⟨?_, le_rfl⟩
          exact hsub
        · intro z hz
          exact Finset.mem_union.mpr (Or.inr hz)
      have hrows : ∀ w ∈ (⟨insert u q.rows, q.summary⟩ : TableauQuery A V).rows,
          w ∈ Fintype.piFinset (fun _ : A => vars ⟨insert u q.rows, q.summary⟩) := by
        intro w hw
        rw [Fintype.mem_piFinset]
        intro b
        exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
      have hcard_le : (⟨insert u q.rows, q.summary⟩ : TableauQuery A V).rows.card ≤
          (Fintype.piFinset fun _ : A => vars ⟨insert u q.rows, q.summary⟩).card :=
        Finset.card_le_card (fun w hw => hrows w hw)
      have hcard_rows : (⟨insert u q.rows, q.summary⟩ : TableauQuery A V).rows.card =
          q.rows.card + 1 :=
        Finset.card_insert_of_notMem hu
      have h1 : meas ⟨insert u q.rows, q.summary⟩ = ((vars q).card,
          (Fintype.piFinset fun _ : A => vars q).card - (q.rows.card + 1)) := by
        simp only [meas, hV, hcard_rows]
      have h2 : meas q = ((vars q).card,
          (Fintype.piFinset fun _ : A => vars q).card - q.rows.card) := rfl
      change Prod.Lex (· < ·) (· < ·) (meas ⟨insert u q.rows, q.summary⟩) (meas q)
      rw [h1, h2]
      apply Prod.Lex.right
      rw [hV] at hcard_le
      have hle : q.rows.card + 1 ≤ (Fintype.piFinset fun _ : A => vars q).card := by
        rw [← hcard_rows]
        exact hcard_le
      exact Nat.sub_lt_sub_left (lt_of_lt_of_le (Nat.lt_succ_self _) hle)
        (Nat.lt_succ_self _)
  · exact InvImage.wf meas (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- **Every chasing sequence is finite.** Over a finite attribute type `A` with decidable
equality and linearly ordered variables, if every join dependency of `J` is over the schema `A`
(`j.IsOver Finset.univ`), there is no infinite sequence of tableau queries starting at `q` in
which each element is obtained from the previous one by a chase step for `F` and `J`. -/
theorem not_exists_infinite_chasingSequence (hJ : ∀ j ∈ J, j.IsOver Finset.univ)
    (q : TableauQuery A V) :
    ¬ ∃ s : ℕ → TableauQuery A V, s 0 = q ∧ ∀ n, ChaseStep F J (s n) (s (n + 1)) := by
  rintro ⟨s, -, hs⟩
  obtain ⟨n, hn⟩ := (chaseStep_wellFounded hJ).not_rel_apply_succ s
  exact hn (hs n)

/-- **Every chasing sequence extends to a terminal one.** Over a finite attribute type `A` with
decidable equality and linearly ordered variables, if every join dependency of `J` is over the
schema `A` (`j.IsOver Finset.univ`), every tableau query `q` reaches, by finitely many chase
steps for `F` and `J`, a terminal tableau query. Applied to the last element of a finite chasing
sequence, this extends the sequence to a terminal one. -/
theorem exists_terminal (hJ : ∀ j ∈ J, j.IsOver Finset.univ) (q : TableauQuery A V) :
    ∃ q', Relation.ReflTransGen (ChaseStep F J) q q' ∧ IsTerminal F J q' := by
  refine (chaseStep_wellFounded (F := F) hJ).induction (C := fun q => ∃ q',
    Relation.ReflTransGen (ChaseStep F J) q q' ∧ IsTerminal F J q') q ?_
  intro q ih
  by_cases hterm : IsTerminal F J q
  · exact ⟨q, Relation.ReflTransGen.refl, hterm⟩
  · simp only [IsTerminal, not_forall, not_not] at hterm
    obtain ⟨q', hstep⟩ := hterm
    obtain ⟨q'', hrt, hterm'⟩ := ih q' hstep
    exact ⟨q'', Relation.ReflTransGen.head hstep hrt, hterm'⟩

/-! ### Soundness -/

/-- **A chase step preserves answers on satisfying relations.** Over a finite attribute type
`A` with decidable equality, linearly ordered variables and values `D` with decidable equality,
let `q'` be obtained from `q` by one chase step for `F` and `J`. On every relation `r` over the
schema `A` (`IsOver Finset.univ r`) that satisfies `F` on `A` (`SatisfiesOn F Finset.univ r`)
and every join dependency of `J`, the two queries have the same answers. -/
theorem ChaseStep.answers_eq [DecidableEq D] {q q' : TableauQuery A V}
    (h : ChaseStep F J q q') {r : Finset (Tuple A D)} (hr : IsOver Finset.univ r)
    (hF : SatisfiesOn F Finset.univ r) (hJr : ∀ j ∈ J, j.HoldsIn r) :
    q'.answers r = q.answers r := by
  cases h with
  | @fd f a u v hf ha hu hv hag hne =>
    set θ : V → V :=
      TableauQuery.subst (max (u a) (v a)) (min (u a) (v a)) with hθ
    ext s
    constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨ν ∘ θ, ?_, ?_⟩
      · intro w hw
        have hw' : θ ∘ w ∈ (q.map θ).rows := Finset.mem_image_of_mem _ hw
        exact hν _ hw'
      · funext b
        simp [TableauQuery.map, Option.map_map]
    · rintro ⟨ν, hν, rfl⟩
      have hHold : f.HoldsIn (↑r : Set (Tuple A D)) :=
        hF f.lhs (Finset.subset_univ _) f.rhs (Finset.subset_univ _) (Derives.mem hf)
      have hu' : valuate ν u ∈ r := hν u hu
      have hv' : valuate ν v ∈ r := hν v hv
      have hagree : ∀ b ∈ f.lhs, valuate ν u b = valuate ν v b := by
        intro b hb
        simp [TableauQuery.valuate, hag b hb]
      have heq : ν (u a) = ν (v a) := by
        have h := hHold _ (Finset.mem_coe.mpr hu') _ (Finset.mem_coe.mpr hv') hagree a ha
        simpa [TableauQuery.valuate] using h
      have hθ_eq : ∀ z, ν (θ z) = ν z := by
        intro z
        by_cases hz : z = max (u a) (v a)
        · subst hz
          have hmin : ν (min (u a) (v a)) = ν (max (u a) (v a)) := by
            rcases le_total (u a) (v a) with hle | hle
            · rw [min_eq_left hle, max_eq_right hle]
              exact heq
            · rw [min_eq_right hle, max_eq_left hle]
              exact heq.symm
          have hθmax : θ (max (u a) (v a)) = min (u a) (v a) := by
            simp [hθ, TableauQuery.subst]
          rw [hθmax]
          exact hmin
        · have hθz : θ z = z := by simp [hθ, TableauQuery.subst, hz]
          rw [hθz]
      refine ⟨ν, ?_, ?_⟩
      · intro w hw
        have hw' : w ∈ q.rows.image (fun u₀ => θ ∘ u₀) := hw
        obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw'
        have h0 := hν w₀ hw₀
        have heqw : valuate ν (θ ∘ w₀) = valuate ν w₀ := by
          funext b
          simp only [TableauQuery.valuate, Function.comp_apply]
          rw [hθ_eq]
        rwa [heqw]
      · funext b
        rw [show (q.map θ).summary b = (q.summary b).map θ from rfl, Option.map_map]
        rcases h : q.summary b with _ | ⟨x⟩
        · rfl
        · simp only [Option.map_some, Function.comp_apply, hθ_eq]
  | @jd j u hj hu hcov =>
    ext s
    constructor
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨ν, ?_, rfl⟩
      intro w hw
      exact hν w (Finset.mem_insert_of_mem hw)
    · rintro ⟨ν, hν, rfl⟩
      have hJd : joinProjections j.schemes r = r := hJr j hj
      have hmem : valuate ν u ∈ r := by
        rw [← hJd]
        rw [mem_joinProjections hr j.schemes (fun S _ => Finset.subset_univ _)]
        refine ⟨?_, ?_⟩
        · obtain ⟨t, ht⟩ : r.Nonempty := by
            by_cases hl : j.schemes = []
            · rw [hl] at hJd
              simp only [joinProjections, List.foldr_nil] at hJd
              rw [← hJd]
              exact ⟨fun _ => none, Finset.mem_singleton_self _⟩
            · obtain ⟨X, hX, -⟩ : ∃ X ∈ j.schemes, True := by
                match hY : j.schemes with
                | [] => exact absurd hY hl
                | Y :: _ => exact ⟨Y, List.mem_cons_self, trivial⟩
              obtain ⟨w, hw, -⟩ := hcov X hX
              exact ⟨valuate ν w, hν w hw⟩
          have htU : t.IsOver (Finset.univ : Finset A) := hr t ht
          have htS : t.IsOver (schemaUnion j.schemes) := by
            have hOver := isOver_joinProjections hr j.schemes (fun S _ => Finset.subset_univ _)
            rw [hJd] at hOver
            exact hOver t ht
          have hSU : schemaUnion j.schemes = Finset.univ := by
            ext b
            simp only [Finset.mem_univ, iff_true]
            exact ((htS b).mp ((htU b).mpr (Finset.mem_univ b)))
          rw [hSU]
          intro b
          simp [TableauQuery.valuate]
        · intro X hX
          obtain ⟨w, hw, hag⟩ := hcov X hX
          have hw' : valuate ν w ∈ r := hν w hw
          have heq : (valuate ν u).restrict X = (valuate ν w).restrict X := by
            funext b
            by_cases hb : b ∈ X
            · simp [Tuple.restrict_apply, hb, TableauQuery.valuate, hag b hb]
            · simp [Tuple.restrict_apply, hb]
          rw [heq]
          exact Finset.mem_image_of_mem _ hw'
      refine ⟨ν, ?_, rfl⟩
      intro w hw
      have hw' : w ∈ insert u q.rows := hw
      rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact hmem
      · exact hν w hw''

/-- **Chasing preserves answers on satisfying relations.** Over a finite attribute type `A`
with decidable equality, linearly ordered variables and values `D` with decidable equality, if
`q'` is reached from `q` by finitely many chase steps for `F` and `J`, then on every relation
`r` over the schema `A` (`IsOver Finset.univ r`) that satisfies `F` on `A`
(`SatisfiesOn F Finset.univ r`) and every join dependency of `J`, the two queries have the same
answers. -/
theorem answers_eq_of_reflTransGen [DecidableEq D] {q q' : TableauQuery A V}
    (h : Relation.ReflTransGen (ChaseStep F J) q q') {r : Finset (Tuple A D)}
    (hr : IsOver Finset.univ r) (hF : SatisfiesOn F Finset.univ r)
    (hJr : ∀ j ∈ J, j.HoldsIn r) :
    q'.answers r = q.answers r := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hs.answers_eq hr hF hJr, ih]

end Cslib.Databases.TableauChase
