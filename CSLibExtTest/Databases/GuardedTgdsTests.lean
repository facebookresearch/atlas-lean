/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.GuardedTgds

/-!
# Tests for guarded and weakly guarded tuple-generating dependencies

* Example 3.3 of Calì, Gottlob and Kifer, with the relations `p₁ = 1` and `p₂ = 2` and the
  variables `X = 0`, `Y = 1`, `Z = 2`, `W = 3`: for `σ₁ : p₁(X, Y), p₂(X, Y) → ∃ Z, p₂(Y, Z)` and
  `σ₂ : p₂(X, Y), p₂(W, X) → p₁(Y, X)`, the affected positions are exactly `(2, 1)` and `(1, 0)`
  (positions are counted from `0`); `σ₁` is guarded and `σ₂` is not; the set `{σ₁, σ₂}` is weakly
  guarded, with the weak guard `p₂(X, Y)` for `σ₂`.
* With no dependencies, a query is entailed by a globally finite database exactly when it holds in
  the database; the database whose relation `0` holds the row `[5]` entails `R₀(x)` but not
  `R₁(x)`.
* The chase of that database by `R₀(x) → ∃ y, R₁(x, y)`: one step, which adds the row `[5, n₀]`
  for a labelled null `n₀`, is a successful chase sequence. The query `R₁(x, y)` is entailed, the
  labelled null sits at the affected position `(1, 1)`, and `(1, 0)` is not affected.
-/

@[expose] public section

namespace Cslib.Databases.TgdEgdChase.GuardedTgdsTests

open Cslib.Databases.ConjunctiveQueries.WithConstants (Term)

/-! ### Example 3.3 of the source -/

/-- The dependency `σ₁ : p₁(X, Y), p₂(X, Y) → ∃ Z, p₂(Y, Z)`. -/
def sigma1 : TGD :=
  ⟨[(1, [Term.var 0, Term.var 1]), (2, [Term.var 0, Term.var 1])],
    [(2, [Term.var 1, Term.var 2])]⟩

/-- The dependency `σ₂ : p₂(X, Y), p₂(W, X) → p₁(Y, X)`. -/
def sigma2 : TGD :=
  ⟨[(2, [Term.var 0, Term.var 1]), (2, [Term.var 3, Term.var 0])],
    [(1, [Term.var 1, Term.var 0])]⟩

/-- The set `{σ₁, σ₂}`. -/
def example33 : Set TGD := {sigma1, sigma2}

-- The position `(2, 1)` (the second argument of `p₂`) is affected: `Z` is existentially
-- quantified in `σ₁`.
example : IsAffected example33 (2, 1) :=
  IsAffected.exVar (T := sigma1) (b := (2, [Term.var 1, Term.var 2])) (y := 2) (by simp [example33])
    (by simp [sigma1]) rfl (by decide)

-- The position `(1, 0)` (the first argument of `p₁`) is affected: `Y` occurs in the body of `σ₂`
-- only at `(2, 1)`.
example : IsAffected example33 (1, 0) := by
  refine IsAffected.univVar (T := sigma2) (b := (1, [Term.var 1, Term.var 0])) (y := 1)
    (by simp [example33]) (by simp [sigma2]) rfl (by decide) ?_
  intro a ha j hj
  simp only [sigma2, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · rcases j with _ | _ | j <;> simp at hj
    exact IsAffected.exVar (T := sigma1) (b := (2, [Term.var 1, Term.var 2])) (y := 2)
      (by simp [example33]) (by simp [sigma1]) rfl (by decide)
  · rcases j with _ | _ | j <;> simp at hj

/-- Every position affected with respect to `{σ₁, σ₂}` is `(2, 1)` or `(1, 0)`. -/
theorem isAffected_example33 {p : ℕ × ℕ} (hp : IsAffected example33 p) :
    p = (2, 1) ∨ p = (1, 0) := by
  induction hp with
  | exVar hT hb hi hy =>
    simp only [example33, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · simp only [sigma1, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rename_i i y
      rcases i with _ | _ | i <;> simp at hi
      · subst hi
        exact absurd hy (by decide)
      · exact Or.inl rfl
    · simp only [sigma2, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rename_i i y
      rcases i with _ | _ | i <;> simp at hi
      · subst hi
        exact absurd hy (by decide)
      · subst hi
        exact absurd hy (by decide)
  | univVar hT hb hi hy hbody ih =>
    simp only [example33, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · simp only [sigma1, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rename_i i y
      rcases i with _ | _ | i <;> simp at hi
      · subst hi
        have h11 := ih (1, [Term.var 0, Term.var 1]) (by simp [sigma1]) 1 rfl
        simp at h11
      · subst hi
        exact absurd hy (by decide)
    · simp only [sigma2, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rename_i i y
      rcases i with _ | _ | i <;> simp at hi
      · exact Or.inr rfl
      · subst hi
        have h20 := ih (2, [Term.var 0, Term.var 1]) (by simp [sigma2]) 0 rfl
        simp at h20

-- The positions `(2, 0)` and `(1, 1)` are not affected.
example : ¬IsAffected example33 (2, 0) := fun h => by simpa using isAffected_example33 h

example : ¬IsAffected example33 (1, 1) := fun h => by simpa using isAffected_example33 h

-- `σ₁` is guarded: its first body atom contains `X` and `Y`.
example : sigma1.IsGuarded := by
  unfold TGD.IsGuarded
  decide

-- `σ₂` is not guarded: neither body atom contains all of `X`, `Y`, `W`.
example : ¬sigma2.IsGuarded := by
  unfold TGD.IsGuarded
  decide

-- The set `{σ₁, σ₂}` is weakly guarded, although `σ₂` is not guarded: `W` occurs at the
-- position `(2, 0)`, which is not affected, so the atom `p₂(X, Y)` is a weak guard of `σ₂`.
example : IsWeaklyGuardedSet example33 := by
  intro T hT
  simp only [example33, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl
  · exact TGD.IsGuarded.isWeaklyGuarded (by unfold TGD.IsGuarded; decide) _
  · refine ⟨(2, [Term.var 0, Term.var 1]), by simp [sigma2], fun v hv hocc => ?_⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 0 := by
      simpa [sigma2, TGD.univVars, atomVars,
        Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] using hv
    rcases hv' with rfl | rfl | rfl | rfl
    · simp
    · simp
    · have h20 := hocc (2, [Term.var 3, Term.var 0]) (by simp [sigma2]) 0 rfl
      simpa using isAffected_example33 h20
    · simp

/-! ### Entailment with no dependencies -/

/-- The database whose relation `0` holds the row `[5]`, all other relations being empty. -/
def fiveDB : ChaseDB := fun r => if r = 0 then {[Term.const 5]} else ∅

/-- A chase database with no rows beyond the relation `N` is globally finite. -/
theorem finiteDB_of_forall_lt {I : ChaseDB} (N : ℕ) (h : ∀ r, N < r → I r = ∅) :
    FiniteDB I :=
  (Set.finite_le_nat N).subset fun r hr => by
    by_contra hlt
    exact hr (h r (by simpa using hlt))

theorem finiteDB_fiveDB : FiniteDB fiveDB :=
  finiteDB_of_forall_lt 0 fun r hr => by simp [fiveDB, show r ≠ 0 by omega]

/-- With no dependencies, the sequence of length zero from `fiveDB` is a successful chase. -/
theorem successful_fiveDB : (chase ∅ ∅).1.successful fiveDB ⟨0, fun _ => fiveDB, some fiveDB⟩ := by
  rw [(chase ∅ ∅).2.2.2.2.2.2.2.2.2.2.1, (chase ∅ ∅).2.2.2.2.2.2.2.2.2.1]
  refine ⟨⟨rfl, finiteDB_fiveDB, fun _ _ => finiteDB_fiveDB,
    fun i hi => absurd hi (Nat.not_lt_zero i), Or.inl ⟨fiveDB, rfl, rfl⟩⟩, fiveDB, rfl, by simp,
    by simp⟩

-- With no dependencies, `fiveDB` entails the query `R₀(x)`.
example : Entails ∅ fiveDB [(0, [Term.var 0])] :=
  ((entails_iff_chase ∅ fiveDB _).1 _ successful_fiveDB).2
    ⟨fun _ => Term.const 5, by simp [fiveDB, Term.subst]⟩

-- With no dependencies, `fiveDB` does not entail the query `R₁(x)`.
example : ¬Entails ∅ fiveDB [(1, [Term.var 0])] := by
  rw [(entails_iff_chase ∅ fiveDB _).1 _ successful_fiveDB]
  rintro ⟨σ, hσ⟩
  simpa [fiveDB] using hσ (1, [Term.var 0]) (by simp)

/-! ### A chase step that creates a labelled null -/

/-- The dependency `R₀(x) → ∃ y, R₁(x, y)`. -/
def extTGD : TGD := ⟨[(0, [Term.var 0])], [(1, [Term.var 0, Term.var 1])]⟩

/-- The extension of the body match `x ↦ 5` by the labelled null `0` for `y`. -/
def extMatch : Match := fun v => if v = 0 then Term.const 5 else Term.var 0

/-- The database after the chase step of `extTGD` on `fiveDB`, which adds the row `[5, n₀]` to
the relation `1`. -/
def stepDB : ChaseDB :=
  addFacts fiveDB (extTGD.head.map fun b => (b.1, b.2.map (Term.subst extMatch)))

theorem mem_stepDB_one : [Term.const 5, Term.var 0] ∈ stepDB 1 := by
  simp [stepDB, addFacts, extTGD, extMatch, Term.subst]

theorem finiteDB_stepDB : FiniteDB stepDB :=
  finiteDB_of_forall_lt 1 fun r hr => by
    simp [stepDB, addFacts, fiveDB, extTGD, show r ≠ 0 by omega, show 1 ≠ r by omega]

/-- The chase sequence of length one from `fiveDB` by `extTGD`. -/
def extSeq : FinChaseData := ⟨1, fun i => if i = 0 then fiveDB else stepDB, some stepDB⟩

theorem finSeq_extSeq : (chase {extTGD} ∅).1.finSeq fiveDB extSeq := by
  have htrig : (chase {extTGD} ∅).1.tgdTrigger extTGD (fun _ => Term.const 5) fiveDB := by
    rw [(chase {extTGD} ∅).2.1]
    exact ⟨rfl, by simp [extTGD, fiveDB, Term.subst]⟩
  have hact : (chase {extTGD} ∅).1.tgdActive extTGD (fun _ => Term.const 5) fiveDB := by
    rw [(chase {extTGD} ∅).2.2.1]
    refine ⟨htrig, ?_⟩
    rintro ⟨τ, -, hτ⟩
    simpa [extTGD, fiveDB] using hτ (1, [Term.var 0, Term.var 1]) (by simp [extTGD])
  have hstep : (chase {extTGD} ∅).1.tgdStep extTGD (fun _ => Term.const 5) fiveDB stepDB := by
    rw [(chase {extTGD} ∅).2.2.2.1]
    refine ⟨rfl, finiteDB_fiveDB, finiteDB_stepDB, htrig, hact, extMatch, ?_, ?_, ?_, rfl⟩
    · intro v hv
      have hv0 : v = 0 := by
        simpa [extTGD, TGD.univVars, atomVars,
          Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] using hv
      simp [extMatch, hv0]
    · intro y hy
      have hy1 : y = 1 := by
        simpa [extTGD, TGD.exVars, atomVars,
          Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] using hy
      refine ⟨0, by simp [extMatch, hy1], ?_⟩
      rintro ⟨r, row, hrow, hmem⟩
      by_cases hr : r = 0
      · subst hr
        simp [fiveDB] at hrow
        simp [hrow] at hmem
      · simp [fiveDB, hr] at hrow
    · intro y₁ hy₁ y₂ hy₂ hne
      have h1 : y₁ = 1 := by
        simpa [extTGD, TGD.exVars, atomVars,
          Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] using hy₁
      have h2 : y₂ = 1 := by
        simpa [extTGD, TGD.exVars, atomVars,
          Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] using hy₂
      exact absurd (h1.trans h2.symm) hne
  rw [(chase {extTGD} ∅).2.2.2.2.2.2.2.2.2.1]
  refine ⟨rfl, finiteDB_fiveDB, fun i hi => ?_, fun i hi => ?_, Or.inl ⟨stepDB, rfl, rfl⟩⟩
  · rcases i with _ | i
    · exact finiteDB_fiveDB
    · exact finiteDB_stepDB
  · have hi0 : i = 0 := by simpa [extSeq] using hi
    subst hi0
    exact Or.inl ⟨extTGD, fun _ => Term.const 5, hstep⟩

theorem successful_extSeq : (chase {extTGD} ∅).1.successful fiveDB extSeq := by
  rw [(chase {extTGD} ∅).2.2.2.2.2.2.2.2.2.2.1]
  refine ⟨finSeq_extSeq, stepDB, rfl, fun T hT => ?_, by simp⟩
  rw [Set.mem_singleton_iff] at hT
  subst hT
  rw [(chase {extTGD} ∅).2.2.2.2.2.2.2.1]
  intro σ hσ
  have h0 := hσ (0, [Term.var 0]) (by simp [extTGD])
  have hσ0 : σ 0 = Term.const 5 := by
    simpa [stepDB, addFacts, extTGD, fiveDB, Term.subst] using h0
  refine ⟨fun v => if v = 0 then σ 0 else Term.var 0, fun v hv => ?_, fun b hb => ?_⟩
  · have hv0 : v = 0 := by
      simpa [extTGD, TGD.univVars, atomVars,
        Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars] using hv
    simp [hv0]
  · simp only [extTGD, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    simpa [hσ0, Term.subst] using mem_stepDB_one

-- The query `R₁(x, y)` is entailed by `fiveDB` under `R₀(x) → ∃ y, R₁(x, y)`.
example : Entails {extTGD} fiveDB [(1, [Term.var 0, Term.var 1])] :=
  ((entails_iff_chase {extTGD} fiveDB _).1 extSeq successful_extSeq).2
    ⟨extMatch, by simpa [extSeq, extMatch, Term.subst] using mem_stepDB_one⟩

-- The labelled null of the chase sits at the affected position `(1, 1)`.
example : IsAffected {extTGD} (1, 1) :=
  (isAffected_of_null_mem_chase {extTGD} fiveDB
      (fun r row hrow n hn => by
        by_cases hr : r = 0
        · subst hr
          simp [fiveDB] at hrow
          simp [hrow] at hn
        · simp [fiveDB, hr] at hrow)).1
    extSeq finSeq_extSeq 1 le_rfl 1 _ (by simpa [extSeq] using mem_stepDB_one) 1 0 rfl

-- The position `(1, 0)` is not affected: the variable `x` occurs in the body at `(0, 0)` only,
-- which is not affected.
example : ¬IsAffected {extTGD} (1, 0) := by
  suffices h : ∀ p, IsAffected {extTGD} p → p = (1, 1) by
    exact fun hp => by simpa using h _ hp
  intro p hp
  induction hp with
  | exVar hT hb hi hy =>
    rw [Set.mem_singleton_iff] at hT
    subst hT
    simp only [extTGD, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    rename_i i y
    rcases i with _ | _ | i <;> simp at hi
    · subst hi
      exact absurd hy (by decide)
    · rfl
  | univVar hT hb hi hy hbody ih =>
    rw [Set.mem_singleton_iff] at hT
    subst hT
    simp only [extTGD, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    rename_i i y
    rcases i with _ | _ | i <;> simp at hi
    · subst hi
      have h00 := ih (0, [Term.var 0]) (by simp [extTGD]) 0 rfl
      simp at h00
    · subst hi
      exact absurd hy (by decide)

end Cslib.Databases.TgdEgdChase.GuardedTgdsTests
