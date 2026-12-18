/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencyChase
import Mathlib.Tactic.FinCases

/-!
# The chase for inclusion dependencies

An inclusion dependency `σ = R[i₁, …, iₘ] ⊆ P[j₁, …, jₘ]` is a `Cslib.Databases.IND` on a
`RelationalSchema`, whose attributes play the role of positions. The chase starts from a finite
set of atoms, an `FDChase.AtomSet` whose terms are constants `C` and variables `V`. For an atom
`R(ū)` it adds the atom `new(σ, ū) = P(v₁, …)`, which copies `u_{i_k}` to position `j_k` and puts
at every other position `ℓ` of `P` a fresh variable determined by `σ`, `ℓ` and the projected tuple
`(u_{i₁}, …, u_{iₘ})` alone. Such variables are the terms `Term.fresh σ ℓ (ū ∘ σ.lhs)`: they are
distinct from the terms of the starting set and from each other, and do not depend on the step at
which they are introduced.

For a set `deps` of inclusion dependencies, each of arity at least one as in the source, a finite
chase sequence applies, at each step, a dependency of `deps` that is applicable, and ends with a
set to which no dependency of `deps` is applicable; an infinite chase sequence applies an
applicable dependency at each step and is fair. The results are the last set and the union of all
the sets, and a result of the chase is the result of a chase sequence of either kind. A chase may
be infinite: the chase of `{R(a, b)}` under `R[2] ⊆ R[1]` is (`InfiniteExample`).

## Main definitions

- `INDChase.Term`: the terms of the chase, with the fresh variables of applied dependencies.
- `INDChase.newAtom`: the atom `new(σ, ū)`.
- `INDChase.Applicable`, `INDChase.Step`: when a dependency applies, and one chase step.
- `INDChase.FiniteChaseSequence`, `INDChase.InfiniteChaseSequence` and their `result`s.
- `INDChase.IsChaseResult`: the results of the chase, those of its finite and infinite sequences.
- `INDChase.HoldsIn`: satisfaction of an inclusion dependency by a possibly infinite set of atoms.

## References

* Marcelo Arenas, Pablo Barceló, Leonid Libkin, Wim Martens and Andreas Pieris,
  *Database Theory: Querying Data*, preliminary version of August 19, 2022,
  <https://github.com/pdm-book/community>, Definitions 11.2 and 11.3 (pp. 77–78), the chase step
  and Definition 11.5 (pp. 79–80), the example after Definition 11.5 (p. 80), and the definition of
  `Chase(S, Σ)` after Lemma 11.6 (p. 81).
-/

@[expose] public section

namespace Cslib.Databases.INDChase

universe u v w x

/-- **Terms of the chase for inclusion dependencies.** A term is either a term of the starting set
of atoms, a constant of `C` or a variable of `V`, or the fresh variable `x_ℓ^{σ, ū'}` that applying
the inclusion dependency `σ` introduces at the position `ℓ` of its right-hand relation for the
projected tuple `ū'`, which lists the terms at the left-hand positions of `σ`. A fresh variable is
determined by `σ`, `ℓ` and `ū'` alone, and differs from every term of the starting set. (Arenas,
Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data*, the chase step before
Definition 11.5.) -/
inductive Term (S : RelationalSchema.{u, v}) (C : Type w) (V : Type x) where
  /-- A constant or a variable of the starting set of atoms. -/
  | input (t : C ⊕ V)
  /-- The fresh variable for the inclusion dependency `σ`, the position `ℓ` of its right-hand
  relation and the projected tuple `u`. -/
  | fresh (σ : IND S) (ℓ : S.Attr σ.target) (u : Fin σ.arity → Term S C V)

variable {S : RelationalSchema.{u, v}} {C : Type w} {V : Type x}

/-- **Atoms.** A relational atom `R(ū)` names a relation `R` of the schema and gives a term at each
of its attributes, the positions of `R`. -/
abbrev Atom (S : RelationalSchema.{u, v}) (T : Type*) := (R : S.Name) × (S.Attr R → T)

/-- **The atoms of a finite atom set.** The set of atoms `R(ū)`, with the terms of `ū` read as terms
of the chase, for the rows `ū` of the extents of the finite atom set `I`. -/
def atomsOf (I : FDChase.AtomSet S C V) : Set (Atom S (Term S C V)) :=
  {A | ∃ t ∈ I.val A.1, A.2 = Term.input ∘ t}

/-- **The atom added by an inclusion dependency.** For `σ = R[i₁, …, iₘ] ⊆ P[j₁, …, jₘ]` and a tuple
`ū` of terms at the positions of `R`, `new(σ, ū)` is the atom `P(v̄)` with `v_{j_k} = u_{i_k}` for
each `k` and, at every other position `ℓ` of `P`, the fresh variable `Term.fresh σ ℓ (ū ∘ σ.lhs)`
determined by `σ`, `ℓ` and the projected tuple `(u_{i₁}, …, u_{iₘ})`. (Arenas, Barceló, Libkin,
Martens and Pieris, *Database Theory: Querying Data*, the chase step before Definition 11.5.) -/
noncomputable def newAtom (σ : IND S) (ū : S.Attr σ.source → Term S C V) :
    Atom S (Term S C V) := by
  classical
  exact ⟨σ.target, fun ℓ =>
    if h : ∃ k, σ.rhs k = ℓ then ū (σ.lhs h.choose) else Term.fresh σ ℓ (ū ∘ σ.lhs)⟩

theorem newAtom_fst (σ : IND S) (ū : S.Attr σ.source → Term S C V) :
    (newAtom σ ū).1 = σ.target :=
  rfl

/-- The atom `new(σ, ū)` copies `u_{i_k}` to the position `j_k`. -/
theorem newAtom_snd_rhs (σ : IND S) (ū : S.Attr σ.source → Term S C V) (k : Fin σ.arity) :
    (newAtom σ ū).2 (σ.rhs k) = ū (σ.lhs k) := by
  classical
  have h : ∃ k', σ.rhs k' = σ.rhs k := ⟨k, rfl⟩
  simp only [newAtom, h, ↓reduceDIte]
  rw [σ.rhs.injective h.choose_spec]

/-- At a position `ℓ` that is no `j_k`, the atom `new(σ, ū)` holds the fresh variable for `σ`, `ℓ`
and the projected tuple. -/
theorem newAtom_snd_of_not_mem (σ : IND S) (ū : S.Attr σ.source → Term S C V)
    {ℓ : S.Attr σ.target} (hℓ : ∀ k, σ.rhs k ≠ ℓ) :
    (newAtom σ ū).2 ℓ = Term.fresh σ ℓ (ū ∘ σ.lhs) := by
  classical
  have h : ¬ ∃ k, σ.rhs k = ℓ := fun ⟨k, hk⟩ => hℓ k hk
  simp only [newAtom, h, ↓reduceDIte]

/-- **`new(σ, ū)` depends only on the projected tuple.** Two tuples with the same terms at the
left-hand positions of `σ` give the same new atom: the chase uses no other part of `ū`, and no
step index. -/
theorem newAtom_congr (σ : IND S) {ū ū' : S.Attr σ.source → Term S C V}
    (h : ū ∘ σ.lhs = ū' ∘ σ.lhs) : newAtom σ ū = newAtom σ ū' := by
  classical
  refine Sigma.ext rfl (heq_of_eq (funext fun ℓ => ?_))
  by_cases hℓ : ∃ k, σ.rhs k = ℓ
  · obtain ⟨k, rfl⟩ := hℓ
    rw [newAtom_snd_rhs, newAtom_snd_rhs]
    exact congrFun h k
  · push Not at hℓ
    rw [newAtom_snd_of_not_mem σ ū hℓ, newAtom_snd_of_not_mem σ ū' hℓ, h]

/-- **Applicability of an inclusion dependency.** The inclusion dependency `σ` with left-hand
relation `R` is applicable to a set of atoms `X` with the tuple `ū` when `R(ū)` belongs to `X` and
the atom `new(σ, ū)` does not. (Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory:
Querying Data*, the chase step and condition 1 of Definition 11.5.) -/
def Applicable (X : Set (Atom S (Term S C V))) (σ : IND S)
    (ū : S.Attr σ.source → Term S C V) : Prop :=
  ⟨σ.source, ū⟩ ∈ X ∧ newAtom σ ū ∉ X

/-- **One chase step.** A step from a set of atoms `X` applies an inclusion dependency of
`deps` that is applicable to `X` with some tuple `ū`, and adds the atom `new(σ, ū)` to `X`.
(Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data*, the chase step
and condition 1 of Definition 11.5.) -/
def Step (deps : Set (IND S)) (X Y : Set (Atom S (Term S C V))) : Prop :=
  ∃ σ ∈ deps, ∃ ū, Applicable X σ ū ∧ Y = insert (newAtom σ ū) X

/-- **Finite chase sequence for inclusion dependencies.** For a set `deps` of inclusion
dependencies, each of arity at least one, and a finite set of atoms `I`, a finite chase sequence
of `I` under `deps` is a sequence `S₀ = I, S₁, …, Sₙ` of sets of atoms in which each `S_{i+1}` is
obtained from `S_i` by applying a dependency of `deps` applicable to `S_i`, and no dependency of
`deps` is applicable to `Sₙ`: for every `σ ∈ deps` and every atom `R(ū)` of `Sₙ` on the left-hand
relation of `σ`, the atom `new(σ, ū)` belongs to `Sₙ`. Its result is `Sₙ`. (Arenas, Barceló,
Libkin, Martens and Pieris, *Database Theory: Querying Data*, Definitions 11.2 and 11.5.) -/
structure FiniteChaseSequence (deps : Set (IND S)) (I : FDChase.AtomSet S C V) where
  /-- Every dependency of `deps` has arity at least one. -/
  arity_pos : ∀ σ ∈ deps, 0 < σ.arity
  /-- The number of steps. -/
  length : ℕ
  /-- The sets of atoms `S₀, S₁, …`; only those up to `length` matter. -/
  sets : ℕ → Set (Atom S (Term S C V))
  /-- The sequence starts from the given finite set of atoms. -/
  sets_zero : sets 0 = atomsOf I
  /-- Each step applies an applicable dependency of `deps`. -/
  step : ∀ i < length, Step deps (sets i) (sets (i + 1))
  /-- No dependency of `deps` is applicable to the last set. -/
  terminal : ∀ σ ∈ deps, ∀ ū, ⟨σ.source, ū⟩ ∈ sets length → newAtom σ ū ∈ sets length

/-- **The result of a finite chase sequence**, its last set of atoms. -/
def FiniteChaseSequence.result {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    (s : FiniteChaseSequence deps I) : Set (Atom S (Term S C V)) :=
  s.sets s.length

/-- **Infinite chase sequence for inclusion dependencies.** For a set `deps` of inclusion
dependencies, each of arity at least one, and a finite set of atoms `I`, an infinite chase
sequence of `I` under `deps` is a sequence `S₀ = I, S₁, S₂, …` of sets of atoms in which each
`S_{i+1}` is obtained from `S_i` by applying a dependency of `deps` applicable to `S_i`, and
which is fair: for every `i`, every `σ ∈ deps` and every atom `R(ū)` of `S_i` on the left-hand
relation of `σ`, the atom `new(σ, ū)` belongs to some later `S_j`. Its result is the union of all
the `S_i`, which may be infinite. (Arenas, Barceló, Libkin, Martens and Pieris, *Database
Theory: Querying Data*, Definitions 11.2 and 11.5.) -/
structure InfiniteChaseSequence (deps : Set (IND S)) (I : FDChase.AtomSet S C V) where
  /-- Every dependency of `deps` has arity at least one. -/
  arity_pos : ∀ σ ∈ deps, 0 < σ.arity
  /-- The sets of atoms `S₀, S₁, …`. -/
  sets : ℕ → Set (Atom S (Term S C V))
  /-- The sequence starts from the given finite set of atoms. -/
  sets_zero : sets 0 = atomsOf I
  /-- Each step applies an applicable dependency of `deps`. -/
  step : ∀ i, Step deps (sets i) (sets (i + 1))
  /-- Fairness: every dependency applicable at some point has been applied later. -/
  fair : ∀ i, ∀ σ ∈ deps, ∀ ū, ⟨σ.source, ū⟩ ∈ sets i → ∃ j > i, newAtom σ ū ∈ sets j

/-- **The result of an infinite chase sequence**, the union of its sets of atoms. -/
def InfiniteChaseSequence.result {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    (s : InfiniteChaseSequence deps I) : Set (Atom S (Term S C V)) :=
  ⋃ i, s.sets i

/-- **The chase for inclusion dependencies.** For a set `deps` of inclusion dependencies and a
finite set of atoms `I`, a set of atoms `X` is a result of the chase of `I` under `deps` when it is
the result of some finite chase sequence of `I` under `deps`, its last set, or the result of some
infinite chase sequence of `I` under `deps`, the union of its sets. Both kinds of chase sequence
require every dependency of `deps` to have arity at least one. (Arenas, Barceló, Libkin, Martens
and Pieris, *Database Theory: Querying Data*, Definition 11.5 (pp. 79–80) and the definition of
`Chase(S, Σ)` as the result of some finite or infinite chase sequence, after Lemma 11.6 (p. 81).) -/
def IsChaseResult (deps : Set (IND S)) (I : FDChase.AtomSet S C V)
    (X : Set (Atom S (Term S C V))) : Prop :=
  (∃ s : FiniteChaseSequence deps I, s.result = X) ∨
    ∃ s : InfiniteChaseSequence deps I, s.result = X

/-- **Database of a set of atoms.** The instance whose extent of each relation `R` is the set of
tuples `ū` with `R(ū)` in the set of atoms `X`; it may be infinite. -/
def toInstance (X : Set (Atom S (Term S C V))) : S.Instance (Term S C V) :=
  fun R => {t | ⟨R, t⟩ ∈ X}

/-- **Satisfaction of an inclusion dependency by a set of atoms.** A possibly infinite set of atoms
`X` satisfies an inclusion dependency `σ` when the database of `X` does (`IND.HoldsIn`).
(Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data*, Definition 11.3,
read on possibly infinite databases.) -/
def HoldsIn (σ : IND S) (X : Set (Atom S (Term S C V))) : Prop :=
  σ.HoldsIn (toInstance X)

/-- A set of atoms that contains `new(σ, ū)` for each of its atoms `R(ū)` on the left-hand relation
of `σ` satisfies `σ`. -/
theorem holdsIn_of_forall_mem_newAtom {σ : IND S} {X : Set (Atom S (Term S C V))}
    (h : ∀ ū, ⟨σ.source, ū⟩ ∈ X → newAtom σ ū ∈ X) : HoldsIn σ X := by
  refine (σ.holdsIn_iff_exists_row _).2 fun ū hū => ⟨(newAtom σ ū).2, h ū hū, fun k => ?_⟩
  rw [newAtom_snd_rhs]

/-- **The result of a finite chase sequence satisfies its dependencies.** The last set of a finite
chase sequence of `I` under `deps` satisfies every inclusion dependency of `deps`. -/
theorem FiniteChaseSequence.holdsIn_result {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    (s : FiniteChaseSequence deps I) {σ : IND S} (hσ : σ ∈ deps) : HoldsIn σ s.result :=
  holdsIn_of_forall_mem_newAtom fun ū hū => s.terminal σ hσ ū hū

/-- Each step of a chase sequence only adds atoms. -/
theorem Step.subset {deps : Set (IND S)} {X Y : Set (Atom S (Term S C V))} (h : Step deps X Y) :
    X ⊆ Y := by
  obtain ⟨σ, -, ū, -, rfl⟩ := h
  exact Set.subset_insert _ _

/-! ### An infinite chase -/

namespace InfiniteExample

/-- **Schema of the example.** One relation `R`, named `()`, with two positions `0` and `1`. -/
def schema : RelationalSchema.{0, 0} where
  Name := Unit
  Attr _ := Fin 2

/-- **The inclusion dependency `R[2] ⊆ R[1]`**, in positions counted from `0`: the values at
position `1` of `R` occur at position `0`. -/
def ind : IND schema :=
  ⟨(), (), 1, ⟨fun _ => (1 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ => (0 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩⟩

/-- **The starting set `{R(a, b)}`**, with the constants `a = false` and `b = true` and no
variables. -/
def start : FDChase.AtomSet schema Bool Empty :=
  ⟨fun _ => {![Sum.inl false, Sum.inl true]}, fun _ => Set.finite_singleton _⟩

/-- The terms `b, x₁, x₂, …` at position `1` of the atoms of the chase: `x_{k+1}` is the fresh
variable for `ind`, position `1` and the projected tuple `(x_k)`. -/
def z : ℕ → Term schema Bool Empty
  | 0 => .input (.inl true)
  | k + 1 => .fresh ind (1 : Fin 2) fun _ => z k

/-- The terms `a, b, x₁, …` at position `0` of the atoms of the chase. -/
def w : ℕ → Term schema Bool Empty
  | 0 => .input (.inl false)
  | k + 1 => z k

/-- The atoms `R(a, b), R(b, x₁), R(x₁, x₂), …` of the chase. -/
def atom (k : ℕ) : Atom schema (Term schema Bool Empty) :=
  ⟨(), (![w k, z k] : Fin 2 → Term schema Bool Empty)⟩

/-- The sets `{R(a, b), …, R(x_{n-1}, x_n)}` of the chase. -/
def chain (n : ℕ) : Set (Atom schema (Term schema Bool Empty)) :=
  {A | ∃ k ≤ n, A = atom k}

theorem z_injective : Function.Injective z := by
  intro m n h
  induction m generalizing n with
  | zero => cases n <;> simp_all [z]
  | succ m ih =>
    cases n with
    | zero => simp [z] at h
    | succ n =>
      obtain ⟨-, -, hu⟩ := Term.fresh.inj h
      exact congrArg (· + 1) (ih (congrFun (eq_of_heq hu) ⟨0, Nat.one_pos⟩))

theorem mk_eq_mk_iff {f g : schema.Attr () → Term schema Bool Empty} :
    (⟨(), f⟩ : Atom schema (Term schema Bool Empty)) = ⟨(), g⟩ ↔ f = g :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => h ▸ rfl⟩

theorem atom_injective : Function.Injective atom := fun _ _ h =>
  z_injective (congrFun (mk_eq_mk_iff.mp h) (1 : Fin 2))

theorem newAtom_atom (k : ℕ) : newAtom ind (atom k).2 = atom (k + 1) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun ℓ => ?_))
  change Fin 2 at ℓ
  fin_cases ℓ
  · exact newAtom_snd_rhs ind (atom k).2 ⟨0, Nat.one_pos⟩
  · exact newAtom_snd_of_not_mem ind (atom k).2 (ℓ := (1 : Fin 2))
      fun _ h => absurd h (by decide : (0 : Fin 2) ≠ 1)

theorem mem_chain_iff {n : ℕ} {ū : schema.Attr () → Term schema Bool Empty} :
    (⟨(), ū⟩ : Atom schema (Term schema Bool Empty)) ∈ chain n ↔ ∃ k ≤ n, ū = (atom k).2 :=
  exists_congr fun _ => and_congr_right fun _ => mk_eq_mk_iff

theorem atom_mem_chain {k n : ℕ} (h : k ≤ n) : atom k ∈ chain n := ⟨k, h, rfl⟩

theorem atom_not_mem_chain {k n : ℕ} (h : n < k) : atom k ∉ chain n := by
  rintro ⟨j, hj, hk⟩
  exact absurd (atom_injective hk) (by omega)

theorem chain_zero : chain 0 = atomsOf start := by
  ext ⟨r, ū⟩
  cases r
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := mem_chain_iff.mp h
    obtain rfl : k = 0 := by omega
    refine ⟨![Sum.inl false, Sum.inl true], rfl, funext fun i => ?_⟩
    change Fin 2 at i
    fin_cases i <;> rfl
  · rintro ⟨t, ht, h⟩
    change t = ![Sum.inl false, Sum.inl true] at ht
    subst ht
    refine mem_chain_iff.mpr ⟨0, le_rfl, ?_⟩
    change ū = Term.input ∘ ![Sum.inl false, Sum.inl true] at h
    rw [h]
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl

theorem step_chain_iff {n : ℕ} {Y : Set (Atom schema (Term schema Bool Empty))} :
    Step {ind} (chain n) Y ↔ Y = chain (n + 1) := by
  constructor
  · rintro ⟨σ, hσ, ū, ⟨hmem, hnew⟩, rfl⟩
    obtain rfl : σ = ind := hσ
    obtain ⟨k, hk, rfl⟩ := mem_chain_iff.mp hmem
    rw [newAtom_atom] at hnew ⊢
    obtain rfl : k = n := by
      by_contra hne
      exact hnew (atom_mem_chain (by omega))
    ext A
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact atom_mem_chain le_rfl
      · exact atom_mem_chain (by omega)
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact Or.inr (atom_mem_chain (by omega))
      · exact Or.inl rfl
  · rintro rfl
    refine ⟨ind, rfl, (atom n).2, ⟨atom_mem_chain le_rfl, ?_⟩, ?_⟩
    · rw [newAtom_atom]
      exact atom_not_mem_chain (by omega)
    · rw [newAtom_atom]
      ext A
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact Or.inr (atom_mem_chain (by omega))
        · exact Or.inl rfl
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact atom_mem_chain le_rfl
        · exact atom_mem_chain (by omega)

/-- **The chase of `{R(a, b)}` under `R[2] ⊆ R[1]` has no finite chase sequence.** Every chase
sequence is forced to add `R(b, x₁)`, then `R(x₁, x₂)`, and so on, and the last atom always makes
the dependency applicable. (Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory:
Querying Data*, the example after Definition 11.5.) -/
theorem not_nonempty_finiteChaseSequence : ¬ Nonempty (FiniteChaseSequence {ind} start) := by
  rintro ⟨s⟩
  have hsets : ∀ i ≤ s.length, s.sets i = chain i := by
    intro i hi
    induction i with
    | zero => rw [s.sets_zero, chain_zero]
    | succ i ih =>
      have h := s.step i (by omega)
      rw [ih (by omega)] at h
      exact step_chain_iff.mp h
  have hterm := s.terminal ind rfl (atom s.length).2
  rw [hsets _ le_rfl, newAtom_atom] at hterm
  exact atom_not_mem_chain (Nat.lt_succ_self _) (hterm (atom_mem_chain le_rfl))

/-- **The infinite chase sequence of `{R(a, b)}` under `R[2] ⊆ R[1]`**, with sets
`{R(a, b), R(b, x₁), …, R(x_{n-1}, x_n)}`. (Arenas, Barceló, Libkin, Martens and Pieris,
*Database Theory: Querying Data*, the example after Definition 11.5.) -/
def infiniteChaseSequence : InfiniteChaseSequence {ind} start where
  arity_pos σ hσ := by
    obtain rfl : σ = ind := hσ
    exact Nat.one_pos
  sets := chain
  sets_zero := chain_zero
  step _ := step_chain_iff.mpr rfl
  fair i σ hσ ū hū := by
    obtain rfl : σ = ind := hσ
    obtain ⟨k, hk, rfl⟩ := mem_chain_iff.mp hū
    exact ⟨i + 1, by omega, by rw [newAtom_atom]; exact atom_mem_chain (by omega)⟩

/-- **The chase of `{R(a, b)}` under `R[2] ⊆ R[1]` is infinite.** The result of its infinite chase
sequence is an infinite set of atoms. -/
theorem infinite_result : infiniteChaseSequence.result.Infinite := by
  refine Set.infinite_of_injective_forall_mem atom_injective fun k => ?_
  exact Set.mem_iUnion.mpr ⟨k, atom_mem_chain le_rfl⟩

end InfiniteExample

end Cslib.Databases.INDChase
