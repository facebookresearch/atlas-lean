/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencyProjection

/-!
# Finite completeness of the inclusion dependency rules

A finite derivation uses hypotheses, reflexivity, simultaneous projection and permutation,
and transitivity at an identical middle projection. For completeness, mark the columns of the
proposed conclusion's source row with distinct values. Keep just those rows whose selections
of marked columns give derivable inclusions from the seed. This is a finite instance: there is
one marker per selected column and one further, unmarked value. Every premise has a witness in
it, obtained by copying the required columns and leaving the rest unmarked.

Reference: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley,
1995, Theorem 9.1.3, pp. 193–195; proof of Theorem 9.2.3, p. 199.
-/

@[expose] public section

namespace Cslib.Databases.IND

variable {S : RelationalSchema}

/-- Finite derivations from inclusion dependencies, using the rules IND1, IND2 and IND3. -/
inductive Derives (F : Set (IND S)) : IND S → Prop where
  /-- A premise is available as a line of the derivation. -/
  | hyp {d} : d ∈ F → Derives F d
  /-- IND1: a projection is included in itself. -/
  | refl (R : S.Name) {k : ℕ} (X : Fin k ↪ S.Attr R) : Derives F ⟨R, R, k, X, X⟩
  /-- IND2: select the same distinct positions in the same order on both sides. -/
  | reindex {d} {k : ℕ} (j : Fin k ↪ Fin d.arity) : Derives F d → Derives F (d.reindex j)
  /-- IND3: compose two inclusions with exactly the same middle projection. -/
  | trans {R P T : S.Name} {k : ℕ} {X : Fin k ↪ S.Attr R} {Y : Fin k ↪ S.Attr P}
      {Z : Fin k ↪ S.Attr T} : Derives F ⟨R, P, k, X, Y⟩ → Derives F ⟨P, T, k, Y, Z⟩ →
      Derives F ⟨R, T, k, X, Z⟩

/-- Each derivation preserves satisfaction, even on instances with infinite extents. -/
theorem Derives.sound {F : Set (IND S)} {d : IND S} (h : Derives F d) {V : Type*}
    (I : S.Instance V) (hF : ∀ f ∈ F, f.HoldsIn I) : d.HoldsIn I := by
  induction h with
  | hyp h => exact hF _ h
  | refl R X => exact holdsIn_refl I R X
  | reindex j _ ih => exact holdsIn_reindex j ih
  | trans _ _ ih₁ ih₂ => exact holdsIn_trans ih₁ ih₂

-- Copy a row onto chosen columns and put the same default everywhere else.
private noncomputable abbrev fill {A W : Type*} {k : ℕ} (X : Fin k ↪ A) (v : Fin k → W)
    (z : W) : A → W := Function.extend X v (fun _ => z)

private theorem fill_at {A W : Type*} {k : ℕ} (X : Fin k ↪ A) (v : Fin k → W)
    (z : W) (i : Fin k) : fill X v z (X i) = v i := X.injective.extend_apply _ _ _

private theorem fill_mem {A W : Type*} {k : ℕ} (X : Fin k ↪ A) {v : Fin k → W}
    {z : W} {s : Set W} (hv : ∀ i, v i ∈ s) (hz : z ∈ s) (a : A) : fill X v z a ∈ s := by
  classical
  unfold fill Function.extend
  split <;> first | apply hv | exact hz

-- A selection that avoids the default must come entirely from the copied columns.
private theorem lift_selection {A W : Type*} {k l : ℕ} (X : Fin k ↪ A) (B : Fin l ↪ A)
    {v : Fin k → W} {z : W} (h : ∀ i, fill X v z (B i) ≠ z) :
    ∃ j : Fin l ↪ Fin k, j.trans X = B := by
  classical
  have hi (i : Fin l) : ∃ t, X t = B i := by
    by_contra hn
    exact h i (by simp [fill, hn])
  let j : Fin l ↪ Fin k := ⟨fun i => (hi i).choose, fun i t e =>
    B.injective ((hi i).choose_spec.symm.trans ((congrArg X e).trans (hi t).choose_spec))⟩
  exact ⟨j, Function.Embedding.ext fun i => (hi i).choose_spec⟩

-- The rows of the separating instance remember every ordered selection of seed markers,
-- including the empty selection. The latter records existence of a row at the indicated relation.
private def markedInstance {V : Type*} (F : Set (IND S)) (d : IND S) (m : Fin d.arity ↪ V)
    (z : V) : S.Instance V := fun R => {t |
  (∀ a, t a ∈ insert z (Set.range m)) ∧
  ∀ {k : ℕ} (i : Fin k ↪ Fin d.arity) (B : Fin k ↪ S.Attr R),
    (∀ p, t (B p) = m (i p)) → Derives F ⟨d.source, R, k, i.trans d.lhs, B⟩}

private theorem markedInstance_finite {V : Type*} (F : Set (IND S)) (d : IND S)
    (m : Fin d.arity ↪ V) (z : V) : (markedInstance F d m z).IsFinite := by
  intro R
  exact (Set.Finite.pi' fun _ : S.Attr R => (Set.finite_range m).insert z).subset
    fun _ ht => ht.1

private theorem seed_mem {V : Type*} (F : Set (IND S)) (d : IND S) (m : Fin d.arity ↪ V)
    (z : V) (hz : ∀ i, m i ≠ z) : fill d.lhs m z ∈ markedInstance F d m z d.source := by
  constructor
  · exact fill_mem _ (fun i => Set.mem_insert_of_mem _ ⟨i, rfl⟩) (Set.mem_insert _ _)
  · intro k i B h
    obtain ⟨j, rfl⟩ := lift_selection d.lhs B (fun p => (h p) ▸ hz (i p))
    have eq : j = i := Function.Embedding.ext fun p => m.injective
      ((fill_at d.lhs m z (j p)).symm.trans (h p))
    subst j
    exact Derives.refl _ _

private theorem premise_holds {V : Type*} {F : Set (IND S)} (d : IND S) (m : Fin d.arity ↪ V)
    (z : V) (hz : ∀ i, m i ≠ z) {f : IND S} (hf : f ∈ F) :
    f.HoldsIn (markedInstance F d m z) := by
  apply (holdsIn_iff_exists_row _ _).2
  intro t ht
  let v := t ∘ f.lhs
  refine ⟨fill f.rhs v z, ⟨?_, ?_⟩, fun i => (fill_at _ v z i).symm⟩
  · exact fill_mem _ (fun i => ht.1 (f.lhs i)) (Set.mem_insert _ _)
  · intro k i B h
    obtain ⟨j, rfl⟩ := lift_selection f.rhs B (fun p => (h p) ▸ hz (i p))
    have prev := ht.2 i (j.trans f.lhs) fun p => (fill_at f.rhs v z (j p)).symm.trans (h p)
    exact prev.trans (Derives.reindex j (Derives.hyp hf))

/-- **Finite completeness of the inclusion dependency rules.** Over a countably infinite value
domain, if all finite instances satisfying the inclusion dependencies in `F` satisfy `d`, then
`d` has a finite derivation from `F` by reflexivity, projection and permutation, and transitivity.
There is no restriction on the arities, including arity zero.

Abiteboul, Hull and Vianu, *Foundations of Databases*, Theorem 9.1.3 and the proof of
Theorem 9.2.3. -/
theorem derives_of_finitelyImplies {V : Type*} (hV : Nonempty (ℕ ≃ V)) {F : Set (IND S)}
    {d : IND S} (h : Dependency.FinitelyImplies V (Dependency.inclusion '' F) (.inclusion d)) :
    Derives F d := by
  obtain ⟨e⟩ := hV
  let m : Fin d.arity ↪ V := ⟨fun i => e (i.val + 1), fun _ _ hij =>
    Fin.ext (Nat.succ.inj (e.injective hij))⟩
  have hz (i : Fin d.arity) : m i ≠ e 0 := fun he => Nat.succ_ne_zero _ (e.injective he)
  have hd : d.HoldsIn (markedInstance F d m (e 0)) := by
    apply h _ (markedInstance_finite _ _ _ _)
    rintro _ ⟨f, hf, rfl⟩
    exact premise_holds d m (e 0) hz hf
  obtain ⟨s, hs, hmatch⟩ := (holdsIn_iff_exists_row _ _).1 hd _ (seed_mem F d m (e 0) hz)
  exact hs.2 (Function.Embedding.refl _) d.rhs fun p => (hmatch p).symm.trans (fill_at _ _ _ p)

end Cslib.Databases.IND

namespace Cslib.Databases

universe u v

/-- **Finite and unrestricted implication coincide for functional and inclusion dependencies.**
Let `V` be a countably infinite value type, given by an equivalence with `ℕ`, and `S` a finite
schema. Both finite implication (`Dependency.FinitelyImplies`) and unrestricted implication
(`Dependency.Implies`) use the same satisfaction relation (`Dependency.HoldsIn`) for schema
dependencies. For every set `F` of functional dependencies on `S` and every functional
dependency `σ` on `S`, `F` finitely implies `σ` if and only if `F` implies `σ` without
restriction; the same equivalence holds when all the hypotheses and the conclusion are
inclusion dependencies. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
Theorem 9.2.3, p. 199, which also covers join dependencies; the formulation over a countably
infinite value type is derived here. -/
theorem finitelyImplies_iff_implies_fd_ind
    (S : RelationalSchema.{u, v}) (V : Type) (hV : Nonempty (ℕ ≃ V)) :
    (∀ (F : Set (Dependency S)) (R : S.Name) (f : FD (S.Attr R)),
      (∀ d ∈ F, ∃ (R' : S.Name) (f' : FD (S.Attr R')), d = Dependency.functional R' f') →
      (Dependency.FinitelyImplies V F (Dependency.functional R f) ↔
        Dependency.Implies V F (Dependency.functional R f))) ∧
    ∀ (F : Set (Dependency S)) (d : IND S),
      (∀ g ∈ F, ∃ (d' : IND S), g = Dependency.inclusion d') →
      (Dependency.FinitelyImplies V F (Dependency.inclusion d) ↔
        Dependency.Implies V F (Dependency.inclusion d)) := by
  refine ⟨fun F R f hF => Dependency.finitelyImplies_iff_implies_functional F R f hF,
    fun F d hF => ⟨fun h => ?_, Dependency.finitelyImplies_of_implies⟩⟩
  have hd : IND.Derives {d' | Dependency.inclusion d' ∈ F} d := by
    apply IND.derives_of_finitelyImplies hV
    intro I hfin hI
    apply h I hfin
    intro g hg
    obtain ⟨d', rfl⟩ := hF g hg
    exact hI _ ⟨d', hg, rfl⟩
  intro I hI
  exact hd.sound I fun f hf => hI _ hf

end Cslib.Databases
