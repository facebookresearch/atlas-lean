/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencies
public import Mathlib.Logic.Relation

/-!
# Unary inclusion dependencies in isolation

A unary inclusion dependency $R[A] \subseteq T[B]$ relates one attribute of a relation $R$ to one
attribute of a relation $T$. A set of them is read as a directed graph on the attributes of the
schema, with an edge from $R.A$ to $T.B$ for each dependency $R[A] \subseteq T[B]$.

Implication is reachability in this graph: reflexivity (UIND1) and transitivity (UIND2) are sound
and complete, for unrestricted and for finite implication alike. Completeness needs two distinct
values. Over a one-element domain, $R[A] \subseteq T[B]$ only says that $T$ is nonempty when $R$
is, so it also implies $R[A] \subseteq T[C]$ for every attribute $C$ of $T$.

## Main results

* `AttrRef.uind_holdsIn_of_reflTransGen`: soundness of the two rules.
* `AttrRef.reflTransGen_of_finitelyImplies`: completeness, with a finite counter-model.
* `AttrRef.uind_implies_iff_reflTransGen`, `AttrRef.uind_finitelyImplies_iff_reflTransGen` and
  `AttrRef.uind_finitelyImplies_iff_implies`: the characterization, and the coincidence of
  finite and unrestricted implication.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  §9.4, rules UIND1 and UIND2, p. 210.
-/

@[expose] public section

namespace Cslib.Databases

variable {S : RelationalSchema} {V : Type*}

/-- **Attribute of a schema.** A relation name together with one of its attributes. These are
the vertices of the graph of a set of unary inclusion dependencies. -/
abbrev AttrRef (S : RelationalSchema) := (R : S.Name) × S.Attr R

/-- **Unary inclusion dependencies of a graph.** For each edge from $R.A$ to $T.B$ in a set of
pairs of attributes, the dependency $R[A] \subseteq T[B]$. -/
def AttrRef.uindDeps (E : Set (AttrRef S × AttrRef S)) : Set (Dependency S) :=
  (fun p => Dependency.inclusion (IND.unary p.1.2 p.2.2)) '' E

/-- Each edge of the graph contributes its unary inclusion dependency. -/
theorem AttrRef.mem_uindDeps {E : Set (AttrRef S × AttrRef S)} {X Y : AttrRef S}
    (h : (X, Y) ∈ E) : Dependency.inclusion (IND.unary X.2 Y.2) ∈ AttrRef.uindDeps E :=
  Set.mem_image_of_mem _ h

/-- **Soundness of UIND1 and UIND2.** In an instance satisfying the unary inclusion dependencies
of a graph, $R[A] \subseteq T[B]$ holds whenever $T.B$ is reachable from $R.A$. Compare
Abiteboul, Hull and Vianu, *Foundations of Databases*, §9.4, rules UIND1 and UIND2, p. 210; the
reachability formulation is derived here. -/
theorem AttrRef.uind_holdsIn_of_reflTransGen {E : Set (AttrRef S × AttrRef S)}
    {I : S.Instance V} (hI : ∀ f ∈ AttrRef.uindDeps E, f.HoldsIn I) {N M : AttrRef S}
    (h : Relation.ReflTransGen (fun X Y => (X, Y) ∈ E) N M) :
    (IND.unary N.2 M.2).HoldsIn I := by
  induction h with
  | refl => exact IND.holdsIn_refl I N.1 _
  | tail _ hYZ ih => exact IND.holdsIn_trans ih (hI _ (AttrRef.mem_uindDeps hYZ))

open Classical in
/-- The row of $R$ that is $d_1$ at the attributes reachable from $N$ and $d_0$ elsewhere. -/
private noncomputable def markedRow (E : Set (AttrRef S × AttrRef S)) (N : AttrRef S)
    (d₀ d₁ : V) (R : S.Name) : S.Attr R → V :=
  fun a => if Relation.ReflTransGen (fun X Y => (X, Y) ∈ E) N ⟨R, a⟩ then d₁ else d₀

/-- The counter-model: each relation holds its constant row $d_0$ and its marked row. -/
private noncomputable def reachInstance (E : Set (AttrRef S × AttrRef S)) (N : AttrRef S)
    (d₀ d₁ : V) : S.Instance V :=
  fun R => {fun _ => d₀, markedRow E N d₀ d₁ R}

private theorem markedRow_of_reach {E : Set (AttrRef S × AttrRef S)} {N : AttrRef S}
    {d₀ d₁ : V} {R : S.Name} {a : S.Attr R}
    (h : Relation.ReflTransGen (fun X Y => (X, Y) ∈ E) N ⟨R, a⟩) :
    markedRow E N d₀ d₁ R a = d₁ := by
  simp only [markedRow, h, ↓reduceIte]

private theorem markedRow_of_not_reach {E : Set (AttrRef S × AttrRef S)} {N : AttrRef S}
    {d₀ d₁ : V} {R : S.Name} {a : S.Attr R}
    (h : ¬Relation.ReflTransGen (fun X Y => (X, Y) ∈ E) N ⟨R, a⟩) :
    markedRow E N d₀ d₁ R a = d₀ := by
  simp only [markedRow, h, ↓reduceIte]

private theorem reachInstance_isFinite (E : Set (AttrRef S × AttrRef S)) (N : AttrRef S)
    (d₀ d₁ : V) : (reachInstance E N d₀ d₁).IsFinite :=
  fun _ => (Set.finite_singleton _).insert _

/-- The counter-model satisfies every dependency of the graph: the constant row is matched by
the constant row, and a marked value $d_1$ is passed along each edge. -/
private theorem reachInstance_satisfies (E : Set (AttrRef S × AttrRef S)) (N : AttrRef S)
    (d₀ d₁ : V) : ∀ f ∈ AttrRef.uindDeps E, f.HoldsIn (reachInstance E N d₀ d₁) := by
  rintro _ ⟨⟨⟨R₁, a₁⟩, ⟨R₂, a₂⟩⟩, hXY, rfl⟩
  change (IND.unary a₁ a₂).HoldsIn (reachInstance E N d₀ d₁)
  rw [IND.unary_holdsIn_iff]
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact ⟨fun _ => d₀, Set.mem_insert _ _, rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp ht
    by_cases hx : Relation.ReflTransGen (fun X Y => (X, Y) ∈ E) N ⟨R₁, a₁⟩
    · refine ⟨markedRow E N d₀ d₁ R₂, Set.mem_insert_of_mem _ rfl, ?_⟩
      rw [markedRow_of_reach hx, markedRow_of_reach (hx.tail hXY)]
    · exact ⟨fun _ => d₀, Set.mem_insert _ _, markedRow_of_not_reach hx⟩

/-- **Completeness of UIND1 and UIND2.** Over a domain with two distinct values, if the unary
inclusion dependencies of a graph finitely imply $R[A] \subseteq T[B]$, then $T.B$ is reachable
from $R.A$. The counter-model is finite: each relation holds a constant row and a row marking
the attributes reachable from $R.A$. Compare Abiteboul, Hull and Vianu, *Foundations of
Databases*, §9.4, p. 210, which states that, for unary inclusion dependencies considered in
isolation, UIND1 and UIND2 are sound and complete for unrestricted and finite implication; the
reachability formulation, and the statement for any value type with two distinct values (weaker
than the book's infinite domain), are derived here. -/
theorem AttrRef.reflTransGen_of_finitelyImplies {E : Set (AttrRef S × AttrRef S)}
    {R T : S.Name} {a : S.Attr R} {b : S.Attr T} {d₀ d₁ : V} (hd : d₀ ≠ d₁)
    (h : Dependency.FinitelyImplies V (AttrRef.uindDeps E) (.inclusion (IND.unary a b))) :
    Relation.ReflTransGen (fun X Y => (X, Y) ∈ E) ⟨R, a⟩ ⟨T, b⟩ := by
  by_contra hNM
  have hI : (IND.unary a b).HoldsIn (reachInstance E ⟨R, a⟩ d₀ d₁) :=
    h _ (reachInstance_isFinite E ⟨R, a⟩ d₀ d₁) (reachInstance_satisfies E ⟨R, a⟩ d₀ d₁)
  obtain ⟨s, hs, hts⟩ := (IND.unary_holdsIn_iff a b _).mp hI (markedRow E ⟨R, a⟩ d₀ d₁ R)
    (Set.mem_insert_of_mem _ rfl)
  rw [markedRow_of_reach (E := E) (d₀ := d₀) (d₁ := d₁) Relation.ReflTransGen.refl] at hts
  rcases Set.mem_insert_iff.mp hs with rfl | hs
  · exact hd hts.symm
  · obtain rfl := Set.mem_singleton_iff.mp hs
    rw [markedRow_of_not_reach hNM] at hts
    exact hd hts.symm

/-- **UIND1 and UIND2 characterize unrestricted implication.** Over a domain with two distinct
values, the unary inclusion dependencies of a graph imply $R[A] \subseteq T[B]$ if and only if
$T.B$ is reachable from $R.A$. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
§9.4, p. 210, which states that, for unary inclusion dependencies considered in isolation, UIND1
and UIND2 are sound and complete for unrestricted and finite implication; the reachability
formulation, and the statement for any value type with two distinct values (weaker than the
book's infinite domain), are derived here. -/
theorem AttrRef.uind_implies_iff_reflTransGen {E : Set (AttrRef S × AttrRef S)} {R T : S.Name}
    {a : S.Attr R} {b : S.Attr T} {d₀ d₁ : V} (hd : d₀ ≠ d₁) :
    Dependency.Implies V (AttrRef.uindDeps E) (.inclusion (IND.unary a b)) ↔
      Relation.ReflTransGen (fun X Y => (X, Y) ∈ E) ⟨R, a⟩ ⟨T, b⟩ :=
  ⟨fun h => AttrRef.reflTransGen_of_finitelyImplies hd (Dependency.finitelyImplies_of_implies h),
    fun h _ hI => AttrRef.uind_holdsIn_of_reflTransGen hI h⟩

/-- **UIND1 and UIND2 characterize finite implication.** Over a domain with two distinct values,
the unary inclusion dependencies of a graph finitely imply $R[A] \subseteq T[B]$ if and only if
$T.B$ is reachable from $R.A$. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
§9.4, p. 210, which states that, for unary inclusion dependencies considered in isolation, UIND1
and UIND2 are sound and complete for unrestricted and finite implication; the reachability
formulation, and the statement for any value type with two distinct values (weaker than the
book's infinite domain), are derived here. -/
theorem AttrRef.uind_finitelyImplies_iff_reflTransGen {E : Set (AttrRef S × AttrRef S)}
    {R T : S.Name} {a : S.Attr R} {b : S.Attr T} {d₀ d₁ : V} (hd : d₀ ≠ d₁) :
    Dependency.FinitelyImplies V (AttrRef.uindDeps E) (.inclusion (IND.unary a b)) ↔
      Relation.ReflTransGen (fun X Y => (X, Y) ∈ E) ⟨R, a⟩ ⟨T, b⟩ :=
  ⟨AttrRef.reflTransGen_of_finitelyImplies hd,
    fun h _ _ hI => AttrRef.uind_holdsIn_of_reflTransGen hI h⟩

/-- **Finite and unrestricted implication coincide for unary inclusion dependencies.** Over a
domain with two distinct values, a set of unary inclusion dependencies finitely implies a unary
inclusion dependency exactly when it implies it without restriction. Compare Abiteboul, Hull
and Vianu, *Foundations of Databases*, §9.4, p. 210, which states that, for unary inclusion
dependencies considered in isolation, UIND1 and UIND2 are sound and complete for unrestricted
and finite implication; the statement for any value type with two distinct values is derived
here. -/
theorem AttrRef.uind_finitelyImplies_iff_implies {E : Set (AttrRef S × AttrRef S)}
    {R T : S.Name} {a : S.Attr R} {b : S.Attr T} {d₀ d₁ : V} (hd : d₀ ≠ d₁) :
    Dependency.FinitelyImplies V (AttrRef.uindDeps E) (.inclusion (IND.unary a b)) ↔
      Dependency.Implies V (AttrRef.uindDeps E) (.inclusion (IND.unary a b)) :=
  (AttrRef.uind_finitelyImplies_iff_reflTransGen hd).trans
    (AttrRef.uind_implies_iff_reflTransGen hd).symm

end Cslib.Databases
