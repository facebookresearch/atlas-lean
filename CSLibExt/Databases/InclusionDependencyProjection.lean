/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencies

/-!
# Projection and permutation of inclusion dependencies

Rule IND2 selects the same sequence of distinct positions on both sides of an inclusion
dependency. The positions need not be increasing: columns may be reordered as well as dropped.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  §9.1, rule IND2 following Definition 9.1.1, p. 193.
-/

@[expose] public section

namespace Cslib.Databases

/-- Select the positions `j` from each ordered list of attributes, leaving the relations unchanged.
The two lists use the same positions, even when the relations have different headings. -/
def IND.reindex {S : RelationalSchema} (d : IND S) {k : ℕ} (j : Fin k ↪ Fin d.arity) : IND S where
  source := d.source
  target := d.target
  arity := k
  lhs := j.trans d.lhs
  rhs := j.trans d.rhs

/-- Selecting all positions in their original order leaves the dependency unchanged. -/
@[simp] theorem IND.reindex_refl {S : RelationalSchema} (d : IND S) :
    d.reindex (Function.Embedding.refl _) = d := rfl

/-- Two selections in succession read the columns at the composite selector. -/
@[simp] theorem IND.reindex_reindex {S : RelationalSchema} (d : IND S) {k l : ℕ}
    (j : Fin k ↪ Fin d.arity) (i : Fin l ↪ Fin k) :
    (d.reindex j).reindex i = d.reindex (i.trans j) := rfl

/-- **Projection and permutation (IND2).** If an instance satisfies an inclusion dependency,
then it still satisfies the inclusion after reading both sides at the same distinct positions,
in any order. A single target row witnesses all the selected positions for each source row. -/
theorem IND.holdsIn_reindex {S : RelationalSchema} {V : Type*} {d : IND S} {I : S.Instance V}
    {k : ℕ} (j : Fin k ↪ Fin d.arity) (h : d.HoldsIn I) : (d.reindex j).HoldsIn I := by
  apply ((d.reindex j).holdsIn_iff_exists_row I).2
  intro t ht
  obtain ⟨s, hs, hmatch⟩ := (d.holdsIn_iff_exists_row I).1 h t ht
  exact ⟨s, hs, fun i => hmatch (j i)⟩

/-- Simultaneously permuting all positions preserves and reflects satisfaction. -/
@[simp] theorem IND.holdsIn_reindex_perm_iff {S : RelationalSchema} {V : Type*} (d : IND S)
    (e : Equiv.Perm (Fin d.arity)) (I : S.Instance V) :
    (d.reindex e.toEmbedding).HoldsIn I ↔ d.HoldsIn I := by
  refine ⟨fun h => ?_, holdsIn_reindex _⟩
  simpa only [reindex_reindex, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
    reindex_refl] using holdsIn_reindex (d := d.reindex e.toEmbedding) e.symm.toEmbedding h

/-- Selecting no positions still requires a target row whenever there is a source row. -/
theorem IND.holdsIn_reindex_zero_iff {S : RelationalSchema} {V : Type*} (d : IND S)
    (j : Fin 0 ↪ Fin d.arity) (I : S.Instance V) :
    (d.reindex j).HoldsIn I ↔ ((I d.source).Nonempty → (I d.target).Nonempty) := by
  rw [(d.reindex j).holdsIn_iff_exists_row I]
  constructor
  · rintro h ⟨t, ht⟩
    obtain ⟨s, hs, _⟩ := h t ht
    exact ⟨s, hs⟩
  · intro h t ht
    obtain ⟨s, hs⟩ := h ⟨t, ht⟩
    exact ⟨s, hs, fun i => Fin.elim0 i⟩

/-- Any set of dependencies that implies an inclusion also implies each simultaneous projection. -/
theorem Dependency.Implies.reindex {S : RelationalSchema} {V : Type*} {F : Set (Dependency S)}
    {d : IND S} (h : Implies V F (.inclusion d)) {k : ℕ} (j : Fin k ↪ Fin d.arity) :
    Implies V F (.inclusion (d.reindex j)) :=
  fun I hF => IND.holdsIn_reindex j (h I hF)

/-- IND2 also applies to an inclusion implied only on instances with finite extents. -/
theorem Dependency.FinitelyImplies.reindex {S : RelationalSchema} {V : Type*}
    {F : Set (Dependency S)} {d : IND S} (h : FinitelyImplies V F (.inclusion d))
    {k : ℕ} (j : Fin k ↪ Fin d.arity) : FinitelyImplies V F (.inclusion (d.reindex j)) :=
  fun I hfin hF => IND.holdsIn_reindex j (h I hfin hF)

end Cslib.Databases
