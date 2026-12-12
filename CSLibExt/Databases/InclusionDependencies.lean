/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fin.VecNotation

/-!
# Inclusion dependencies and finite implication

The two sides of an inclusion dependency may name different relations, with different
attributes. Their projections are comparable because both produce tuples indexed by the same
`Fin k`. The embeddings selecting columns enforce distinctness on each side, not across sides.

An instance gives one extent (set of rows) per relation. Both implication predicates are
relative to a fixed common value type `V`, of any universe level; take `V = ℕ` for the book's
countably infinite domain. They differ only in which instances are quantified over, not in the
type of values allowed. Functional dependencies use `FD.HoldsIn` on the named extent.

Over `ℕ` (the book's countably infinite domain), finite implication is strictly weaker than
unrestricted implication; over a finite value type every instance is finite, so the two
notions coincide. In the separating example of Theorem 9.2.2 (namespace `FiniteImplication`),
`{A → B, R[A] ⊆ R[B]}` finitely implies both `R[B] ⊆ R[A]` and `B → A` over every value type,
but implies neither over `ℕ`: two infinite instances (Figure 9.1) are counter-models.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  §§3.1–3.3 (schemas, tuples and instances), Definition 9.1.1 (inclusion dependency),
  Definition 9.2.1 (unrestricted and finite implication), and Theorem 9.2.2 with Figure 9.1.
-/

@[expose] public section

namespace Cslib.Databases

universe u v

/-- **Relational schema.**
A relational schema has a nonempty finite type of relation names and, for each name, a
finite type of attributes. A relation may have no attributes. -/
structure RelationalSchema where
  /-- Names of the relations in the schema. -/
  Name : Type u
  /-- Attributes belonging to each relation name. -/
  Attr : Name → Type v
  [nonempty_name : Nonempty Name]
  [finite_name : Finite Name]
  [finite_attr : ∀ R, Finite (Attr R)]

attribute [instance] RelationalSchema.nonempty_name RelationalSchema.finite_name
  RelationalSchema.finite_attr

/-- **Database instance.**
An instance over a value domain $V$ assigns to each relation name $R$ a set of rows.
Each row is a total function from the attributes of $R$ to $V$. The extent of a relation
may be empty, finite or infinite. -/
abbrev RelationalSchema.Instance (S : RelationalSchema) (V : Type*) :=
  (R : S.Name) → Set (S.Attr R → V)

variable {S : RelationalSchema} {V : Type*}

/-- **Finite database instance.**
A database instance is finite when the extent of every relation in the schema is a finite
set of rows. This imposes no finiteness assumption on the ambient value domain. -/
def RelationalSchema.Instance.IsFinite (I : S.Instance V) : Prop := ∀ R, (I R).Finite

/-- **Finite instances and their tagged rows.** An instance on a relational schema has finite
extents exactly when the set of all pairs consisting of a relation name and a row of its extent
is finite. The schema has finitely many relation names even when the value domain is infinite. -/
theorem RelationalSchema.Instance.isFinite_iff_finite_tagged_rows (I : S.Instance V) :
    I.IsFinite ↔ (⋃ R, Sigma.mk R '' I R).Finite := by
  constructor
  · intro h
    exact Set.finite_iUnion fun R => (h R).image (Sigma.mk R)
  · intro h R
    exact (h.subset (Set.subset_iUnion (fun P => Sigma.mk P '' I P) R)).of_finite_image
      sigma_mk_injective.injOn

/-- **Row images preserve finite instances.** On the same schema, take the image of each
relation's finite extent under a function on its rows. The resulting instance has finite extents,
even if the new value domain is infinite. -/
theorem RelationalSchema.Instance.IsFinite.image {W : Type*} {I : S.Instance V}
    (hI : I.IsFinite) (f : (R : S.Name) → (S.Attr R → V) → (S.Attr R → W)) :
    RelationalSchema.Instance.IsFinite (S := S) (fun R => f R '' I R) :=
  fun R => (hI R).image (f R)

/-- **Active domain of a database instance.**
The active domain of an instance is the set of values that actually occur in a row of
some relation, in at least one of its attributes. -/
def RelationalSchema.Instance.activeDomain (I : S.Instance V) : Set V :=
  ⋃ R, ⋃ t ∈ I R, Set.range t

/-- **Finite extents and finite active domain.**
On a finite schema with finitely many attributes per relation, the extents of an instance
are all finite if and only if its active domain is finite. -/
theorem RelationalSchema.Instance.isFinite_iff_finite_activeDomain (I : S.Instance V) :
    I.IsFinite ↔ I.activeDomain.Finite := by
  constructor
  · intro h
    exact Set.finite_iUnion fun R => (h R).biUnion fun t _ => Set.finite_range t
  · intro h R
    refine (Set.Finite.pi' fun _ : S.Attr R => h).subset ?_
    intro t ht a
    exact Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ⟨a, rfl⟩⟩⟩⟩

/-- **Ordered projection of a relation.**
Project a set of rows onto an ordered sequence of $k$ distinct attributes. The result
consists of the functions on the $k$ positions obtained by reading a row at those attributes,
in order. -/
def orderedProjection {A : Type*} {k : ℕ} (cols : Fin k ↪ A) (r : Set (A → V)) :
    Set (Fin k → V) := (fun t => t ∘ cols) '' r

/-- **Syntax of an inclusion dependency.**
An inclusion dependency on a schema consists of relation names $R,S$ (possibly equal), a
common arity $k$, and two ordered sequences of $k$ distinct attributes, one of $R$ and one of
$S$. Distinctness is required separately within each sequence. -/
structure IND (S : RelationalSchema) where
  /-- Relation from which projected rows must be matched. -/
  source : S.Name
  /-- Relation in which to find the matching rows. -/
  target : S.Name
  /-- Common length of the two attribute sequences. -/
  arity : ℕ
  /-- Ordered source attributes, without repetition. -/
  lhs : Fin arity ↪ S.Attr source
  /-- Ordered target attributes, without repetition. -/
  rhs : Fin arity ↪ S.Attr target

/-- **Satisfaction of an inclusion dependency.**
An instance satisfies the inclusion dependency $R[A_1,\ldots,A_k]\subseteq S[B_1,\ldots,B_k]$
when the projection of the extent of $R$ on the indicated sequence is a subset of the
corresponding projection of the extent of $S$. The projected objects are whole ordered tuples. -/
def IND.HoldsIn (d : IND S) (I : S.Instance V) : Prop :=
  orderedProjection d.lhs (I d.source) ⊆ orderedProjection d.rhs (I d.target)

/-- **A joint witness for a projected row.**
Projection inclusion is equivalent to the joint witness condition: for every source row
there is a single target row agreeing at *all* corresponding positions. -/
theorem IND.holdsIn_iff_exists_row (d : IND S) (I : S.Instance V) :
    d.HoldsIn I ↔ ∀ t ∈ I d.source, ∃ s ∈ I d.target, ∀ i, t (d.lhs i) = s (d.rhs i) := by
  constructor
  · intro h t ht
    obtain ⟨s, hs, he⟩ := h ⟨t, ht, rfl⟩
    exact ⟨s, hs, fun i => congrFun he.symm i⟩
  · rintro h _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, he⟩ := h t ht
    exact ⟨s, hs, funext fun i => (he i).symm⟩

/-- **Reflexivity of projection inclusion.**
Every instance satisfies self-inclusion on the same ordered sequence of attributes. -/
theorem IND.holdsIn_refl (I : S.Instance V) (R : S.Name) {k : ℕ} (X : Fin k ↪ S.Attr R) :
    (IND.mk R R k X X).HoldsIn I := fun _ h => h

/-- **Transitivity of projection inclusion.**
In one instance, inclusion from $R[X]$ to $T[Z]$ follows from inclusions from $R[X]$ to
$S[Y]$ and from that very same ordered projection $S[Y]$ to $T[Z]$. -/
theorem IND.holdsIn_trans {I : S.Instance V} {R P T : S.Name} {k : ℕ}
    {X : Fin k ↪ S.Attr R} {Y : Fin k ↪ S.Attr P} {Z : Fin k ↪ S.Attr T}
    (h₁ : (IND.mk R P k X Y).HoldsIn I) (h₂ : (IND.mk P T k Y Z).HoldsIn I) :
    (IND.mk R T k X Z).HoldsIn I := fun _ h => h₂ (h₁ h)

/-- **Functional and inclusion dependencies on a schema.**
A schema dependency is either a functional dependency on one named relation's attributes
or an inclusion dependency between ordered projections on the schema. -/
inductive Dependency (S : RelationalSchema) where
  | functional (R : S.Name) (f : FD (S.Attr R))
  | inclusion (d : IND S)

/-- **Satisfaction of a schema dependency.**
A functional dependency on $R$ holds in a database instance when it holds in the extent
of $R$. An inclusion dependency holds when the indicated projection inclusion holds in that
same instance. -/
def Dependency.HoldsIn (d : Dependency S) (I : S.Instance V) : Prop :=
  match d with
  | .functional R f => f.HoldsIn (I R)
  | .inclusion i => i.HoldsIn I

/-- **Unrestricted implication of dependencies.**
Over a fixed common value domain, a set of dependencies implies a dependency without
restriction if every instance satisfying every hypothesis also satisfies the conclusion.
Relation extents may be infinite. -/
def Dependency.Implies (V : Type*) (F : Set (Dependency S)) (d : Dependency S) : Prop :=
  ∀ I : S.Instance V, (∀ f ∈ F, f.HoldsIn I) → d.HoldsIn I

/-- **Finite implication of dependencies.**
Over a fixed common value domain, a set of dependencies finitely implies a dependency if
every instance with finite relation extents satisfying every hypothesis also satisfies the
conclusion. The value domain itself need not be finite. -/
def Dependency.FinitelyImplies (V : Type*) (F : Set (Dependency S)) (d : Dependency S) : Prop :=
  ∀ I : S.Instance V, I.IsFinite → (∀ f ∈ F, f.HoldsIn I) → d.HoldsIn I

/-- **Unrestricted implication gives finite implication.**
Unrestricted implication over a value domain entails finite implication over the same domain
and schema, with the same hypotheses and conclusion. -/
theorem Dependency.finitelyImplies_of_implies {F : Set (Dependency S)} {d : Dependency S}
    (h : Implies V F d) : FinitelyImplies V F d := fun I _ hF => h I hF

/-! ### Over the natural numbers, finite implication is strictly weaker -/

namespace FiniteImplication

/-- **Schema of the separating example.**
A single relation $R$, named `()`, with the two attributes $A = 0$ and $B = 1$. -/
def schema : RelationalSchema.{0, 0} where
  Name := Unit
  Attr _ := Fin 2

/-- **The column sequence $[A]$.** The one-attribute sequence of $R$ reading $A$. -/
def colA : Fin 1 ↪ schema.Attr () := ⟨fun _ => (0 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩

/-- **The column sequence $[B]$.** The one-attribute sequence of $R$ reading $B$. -/
def colB : Fin 1 ↪ schema.Attr () := ⟨fun _ => (1 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩

/-- **The functional dependency $A \to B$ on $R$.** -/
def fdAB : Dependency schema := .functional () (⟨{0}, {1}⟩ : FD (Fin 2))

/-- **The functional dependency $B \to A$ on $R$.** -/
def fdBA : Dependency schema := .functional () (⟨{1}, {0}⟩ : FD (Fin 2))

/-- **The inclusion dependency $R[A] \subseteq R[B]$.** -/
def indAB : IND schema := ⟨(), (), 1, colA, colB⟩

/-- **The inclusion dependency $R[B] \subseteq R[A]$.** -/
def indBA : IND schema := ⟨(), (), 1, colB, colA⟩

/-- **Hypotheses of the separating example.**
The set $F = \{A \to B,\ R[A] \subseteq R[B]\}$ from the proof of Theorem 9.2.2. -/
def deps : Set (Dependency schema) := {fdAB, .inclusion indAB}

/-- **The instance of Figure 9.1(a).**
The infinite extent of $R$ consisting of the rows $(A, B) = (n + 1, n)$ for all
$n \in \mathbb{N}$. -/
def descending : schema.Instance ℕ := fun _ => Set.range fun n : ℕ => ![n + 1, n]

/-- **The instance of Figure 9.1(b).**
The infinite extent of $R$ consisting of the row $(1, 1)$ and the rows $(n + 2, n + 1)$ for all
$n \in \mathbb{N}$. -/
def descendingWithLoop : schema.Instance ℕ :=
  fun _ => insert ![1, 1] (Set.range fun n : ℕ => ![n + 2, n + 1])

/-- **Row form of the inclusion dependency $R[A] \subseteq R[B]$.** -/
private theorem holdsIn_indAB_iff {V : Type*} (I : schema.Instance V) :
    indAB.HoldsIn I ↔ ∀ t ∈ I (), ∃ s ∈ I (), t (0 : Fin 2) = s (1 : Fin 2) := by
  rw [indAB.holdsIn_iff_exists_row I]
  simp only [indAB, Fin.forall_fin_one]
  rfl

/-- **Row form of the inclusion dependency $R[B] \subseteq R[A]$.** -/
private theorem holdsIn_indBA_iff {V : Type*} (I : schema.Instance V) :
    indBA.HoldsIn I ↔ ∀ t ∈ I (), ∃ s ∈ I (), t (1 : Fin 2) = s (0 : Fin 2) := by
  rw [indBA.holdsIn_iff_exists_row I]
  simp only [indBA, Fin.forall_fin_one]
  rfl

/-- **Row form of the functional dependency $A \to B$.** -/
private theorem holdsIn_fdAB_iff {V : Type*} (I : schema.Instance V) :
    fdAB.HoldsIn I ↔
      ∀ t ∈ I (), ∀ u ∈ I (), t (0 : Fin 2) = u (0 : Fin 2) → t (1 : Fin 2) = u (1 : Fin 2) := by
  change (⟨{0}, {1}⟩ : FD (Fin 2)).HoldsIn (I ()) ↔ _
  simp only [FD.HoldsIn, Finset.mem_singleton, forall_eq]
  rfl

/-- **Row form of the functional dependency $B \to A$.** -/
private theorem holdsIn_fdBA_iff {V : Type*} (I : schema.Instance V) :
    fdBA.HoldsIn I ↔
      ∀ t ∈ I (), ∀ u ∈ I (), t (1 : Fin 2) = u (1 : Fin 2) → t (0 : Fin 2) = u (0 : Fin 2) := by
  change (⟨{1}, {0}⟩ : FD (Fin 2)).HoldsIn (I ()) ↔ _
  simp only [FD.HoldsIn, Finset.mem_singleton, forall_eq]
  rfl

/-- **Row form of the hypotheses.** An instance satisfies $\{A \to B,\ R[A] \subseteq R[B]\}$
exactly when any two rows agreeing on $A$ agree on $B$, and every row's $A$-value is the
$B$-value of some row. -/
private theorem holdsIn_deps_iff {V : Type*} (I : schema.Instance V) :
    (∀ f ∈ deps, f.HoldsIn I) ↔
      (∀ t ∈ I (), ∀ u ∈ I (), t (0 : Fin 2) = u (0 : Fin 2) → t (1 : Fin 2) = u (1 : Fin 2)) ∧
        ∀ t ∈ I (), ∃ s ∈ I (), t (0 : Fin 2) = s (1 : Fin 2) := by
  rw [← holdsIn_fdAB_iff, ← holdsIn_indAB_iff]
  simp only [deps, Set.forall_mem_insert, Set.forall_mem_singleton, Dependency.HoldsIn]

/-- **The finite projections on $A$ and on $B$ coincide.**
In a finite instance satisfying $\{A \to B, R[A] \subseteq R[B]\}$, the finite set of values
occurring under $A$ equals the finite set of values occurring under $B$: the inclusion gives
one direction, and the functional dependency makes the choice of $B$-values from $A$-values
surjective, so both sides have the same cardinality. -/
private theorem proj_image_eq {V : Type*} [DecidableEq V] (I : schema.Instance V)
    (hfin : I.IsFinite) (h : ∀ f ∈ deps, f.HoldsIn I) :
    (hfin ()).toFinset.image (fun t : Fin 2 → V => t (0 : Fin 2)) =
      (hfin ()).toFinset.image (fun t : Fin 2 → V => t (1 : Fin 2)) := by
  obtain ⟨hFD, hIND⟩ := (holdsIn_deps_iff I).mp h
  set r : Finset (Fin 2 → V) := (hfin ()).toFinset with hr
  set pA : Finset V := r.image (fun t : Fin 2 → V => t (0 : Fin 2)) with hpA
  set pB : Finset V := r.image (fun t : Fin 2 → V => t (1 : Fin 2)) with hpB
  have hsub : pA ⊆ pB := by
    intro v hv
    rw [hpA, Finset.mem_image] at hv
    obtain ⟨t, htr, htv⟩ := hv
    have htI : t ∈ I () := ((hfin ()).mem_toFinset).mp htr
    obtain ⟨s, hsI, hst⟩ := hIND t htI
    have hsR : s ∈ r := ((hfin ()).mem_toFinset).mpr hsI
    rw [hpB, Finset.mem_image]
    exact ⟨s, hsR, hst.symm.trans htv⟩
  have hex : ∀ a : { v // v ∈ pA }, ∃ t : Fin 2 → V, t ∈ r ∧ t (0 : Fin 2) = a.val := by
    intro a
    exact Finset.mem_image.mp a.property
  choose g hg using hex
  have hsurj : Set.SurjOn
      (fun a => if h : a ∈ pA then (g ⟨a, h⟩) (1 : Fin 2) else a) ↑pA ↑pB := by
    intro b hb
    have hb' : b ∈ pB := Finset.mem_coe.mp hb
    rw [hpB, Finset.mem_image] at hb'
    obtain ⟨u, hur, hub⟩ := hb'
    have huI : u ∈ I () := ((hfin ()).mem_toFinset).mp hur
    have ha : u (0 : Fin 2) ∈ pA := by
      rw [hpA, Finset.mem_image]
      exact ⟨u, hur, rfl⟩
    rw [Set.mem_image]
    refine ⟨u (0 : Fin 2), Finset.mem_coe.mpr ha, ?_⟩
    rw [dite_eq_left ha]
    have htI : g ⟨u (0 : Fin 2), ha⟩ ∈ I () :=
      ((hfin ()).mem_toFinset).mp (hg ⟨u (0 : Fin 2), ha⟩).1
    have h0 : (g ⟨u (0 : Fin 2), ha⟩) (0 : Fin 2) = u (0 : Fin 2) :=
      (hg ⟨u (0 : Fin 2), ha⟩).2
    have h1 : (g ⟨u (0 : Fin 2), ha⟩) (1 : Fin 2) = u (1 : Fin 2) := hFD _ htI _ huI h0
    exact h1.trans hub
  have hcard : pB.card ≤ pA.card := Finset.card_le_card_of_surjOn _ hsurj
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- **Figure 9.1(a) satisfies the hypotheses.** -/
theorem descending_holdsIn_deps : ∀ f ∈ deps, f.HoldsIn descending := by
  refine (holdsIn_deps_iff descending).mpr ⟨?_, ?_⟩
  · intro t ht u hu htu
    have ht' : t ∈ Set.range (fun n : ℕ => ![n + 1, n]) := ht
    have hu' : u ∈ Set.range (fun n : ℕ => ![n + 1, n]) := hu
    obtain ⟨n, rfl⟩ := Set.mem_range.mp ht'
    obtain ⟨m, rfl⟩ := Set.mem_range.mp hu'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htu ⊢
    omega
  · intro t ht
    have ht' : t ∈ Set.range (fun n : ℕ => ![n + 1, n]) := ht
    obtain ⟨n, rfl⟩ := Set.mem_range.mp ht'
    refine ⟨![n + 2, n + 1], ?_, ?_⟩
    · exact Set.mem_range.mpr ⟨n + 1, rfl⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Figure 9.1(a) violates $R[B] \subseteq R[A]$.** The value $0$ occurs under $B$ only. -/
theorem not_holdsIn_indBA_descending : ¬ indBA.HoldsIn descending := by
  intro h
  rw [holdsIn_indBA_iff descending] at h
  have hmem : ![1, 0] ∈ descending () := Set.mem_range.mpr ⟨0, rfl⟩
  obtain ⟨s, hs, he⟩ := h _ hmem
  have hs' : s ∈ Set.range (fun n : ℕ => ![n + 1, n]) := hs
  obtain ⟨m, rfl⟩ := Set.mem_range.mp hs'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he
  omega

/-- **Figure 9.1(b) satisfies the hypotheses.** -/
theorem descendingWithLoop_holdsIn_deps : ∀ f ∈ deps, f.HoldsIn descendingWithLoop := by
  refine (holdsIn_deps_iff descendingWithLoop).mpr ⟨?_, ?_⟩
  · intro t ht u hu htu
    rcases Set.mem_insert_iff.mp ht with rfl | hmem_t
    · rcases Set.mem_insert_iff.mp hu with rfl | hmem_u
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htu ⊢
      · obtain ⟨m, rfl⟩ := Set.mem_range.mp hmem_u
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htu ⊢; omega
    · obtain ⟨n, rfl⟩ := Set.mem_range.mp hmem_t
      rcases Set.mem_insert_iff.mp hu with rfl | hmem_u
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htu ⊢; omega
      · obtain ⟨m, rfl⟩ := Set.mem_range.mp hmem_u
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htu ⊢; omega
  · intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | hmem_t
    · refine ⟨![1, 1], Set.mem_insert_iff.mpr (Or.inl rfl), ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · obtain ⟨n, rfl⟩ := Set.mem_range.mp hmem_t
      refine ⟨![n + 3, n + 2], Set.mem_insert_iff.mpr (Or.inr ⟨n + 1, rfl⟩), ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Figure 9.1(b) violates $B \to A$.** The rows $(1, 1)$ and $(2, 1)$ agree on $B$ only. -/
theorem not_holdsIn_fdBA_descendingWithLoop : ¬ fdBA.HoldsIn descendingWithLoop := by
  intro h
  rw [holdsIn_fdBA_iff descendingWithLoop] at h
  have hmem_loop : ![1, 1] ∈ descendingWithLoop () :=
    Set.mem_insert_iff.mpr (Or.inl rfl)
  have hmem0 : ![2, 1] ∈ descendingWithLoop () :=
    Set.mem_insert_iff.mpr (Or.inr ⟨0, rfl⟩)
  have hcon := h _ hmem_loop _ hmem0 (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one])
  simp only [Matrix.cons_val_zero] at hcon
  omega

/-- **Finite implication of an inclusion dependency** (Theorem 9.2.2(a)).
Over any value domain, $\{A \to B,\ R[A] \subseteq R[B]\}$ finitely implies
$R[B] \subseteq R[A]$. -/
theorem finitelyImplies_indBA (V : Type*) :
    Dependency.FinitelyImplies V deps (.inclusion indBA) := by
  classical
  intro I hfin h
  have hpApB := proj_image_eq I hfin h
  change indBA.HoldsIn I
  rw [holdsIn_indBA_iff I]
  intro t ht
  have htR : t ∈ (hfin ()).toFinset := ((hfin ()).mem_toFinset).mpr ht
  have h1B : t (1 : Fin 2) ∈ (hfin ()).toFinset.image (fun t : Fin 2 → V => t (1 : Fin 2)) :=
    Finset.mem_image.mpr ⟨t, htR, rfl⟩
  rw [← hpApB] at h1B
  obtain ⟨s, hsR, hst⟩ := Finset.mem_image.mp h1B
  exact ⟨s, ((hfin ()).mem_toFinset).mp hsR, hst.symm⟩

/-- **No unrestricted implication of the inclusion dependency** (Theorem 9.2.2(a)).
Over $\mathbb{N}$, $\{A \to B,\ R[A] \subseteq R[B]\}$ does not imply $R[B] \subseteq R[A]$:
Figure 9.1(a) is a counter-model. -/
theorem not_implies_indBA : ¬ Dependency.Implies ℕ deps (.inclusion indBA) := by
  intro h
  exact not_holdsIn_indBA_descending (h descending descending_holdsIn_deps)

/-- **Finite implication of a functional dependency** (Theorem 9.2.2(b)).
Over any value domain, $\{A \to B,\ R[A] \subseteq R[B]\}$ finitely implies $B \to A$. -/
theorem finitelyImplies_fdBA (V : Type*) : Dependency.FinitelyImplies V deps fdBA := by
  classical
  intro I hfin h
  obtain ⟨hFD, -⟩ := (holdsIn_deps_iff I).mp h
  set r : Finset (Fin 2 → V) := (hfin ()).toFinset with hr
  have hpApB : r.image (fun t : Fin 2 → V => t (0 : Fin 2)) =
      r.image (fun t : Fin 2 → V => t (1 : Fin 2)) := proj_image_eq I hfin h
  have hinj0 : Set.InjOn (fun t : Fin 2 → V => t (0 : Fin 2)) ↑r := by
    intro t ht u hu htu
    have htR : t ∈ r := Finset.mem_coe.mp ht
    have huR : u ∈ r := Finset.mem_coe.mp hu
    have htI : t ∈ I () := ((hfin ()).mem_toFinset).mp htR
    have huI : u ∈ I () := ((hfin ()).mem_toFinset).mp huR
    have htu' : t (0 : Fin 2) = u (0 : Fin 2) := htu
    have h1 : t (1 : Fin 2) = u (1 : Fin 2) := hFD t htI u huI htu'
    have hall : ∀ a : Fin 2, t a = u a := by
      simp only [Fin.forall_fin_two]
      exact ⟨htu', h1⟩
    exact funext hall
  have hcardA : (r.image (fun t : Fin 2 → V => t (0 : Fin 2))).card = r.card :=
    Finset.card_image_of_injOn hinj0
  have hcardB : (r.image (fun t : Fin 2 → V => t (1 : Fin 2))).card = r.card := by
    rw [← hpApB]
    exact hcardA
  have hinj1 : Set.InjOn (fun t : Fin 2 → V => t (1 : Fin 2)) ↑r :=
    Finset.injOn_of_card_image_eq hcardB
  rw [holdsIn_fdBA_iff I]
  intro t ht u hu htu
  have htR : t ∈ r := ((hfin ()).mem_toFinset).mpr ht
  have huR : u ∈ r := ((hfin ()).mem_toFinset).mpr hu
  have heq : t = u := hinj1 (Finset.mem_coe.mpr htR) (Finset.mem_coe.mpr huR) htu
  rw [heq]

/-- **No unrestricted implication of the functional dependency** (Theorem 9.2.2(b)).
Over $\mathbb{N}$, $\{A \to B,\ R[A] \subseteq R[B]\}$ does not imply $B \to A$:
Figure 9.1(b) is a counter-model. -/
theorem not_implies_fdBA : ¬ Dependency.Implies ℕ deps fdBA := by
  intro h
  exact not_holdsIn_fdBA_descendingWithLoop (h descendingWithLoop descendingWithLoop_holdsIn_deps)

end FiniteImplication

/-! ### Unary inclusion dependencies and the cycle rules -/

/-- **Unary inclusion dependency.** The inclusion dependency $R[A] \subseteq T[B]$ between one
attribute $A$ of $R$ and one attribute $B$ of $T$. -/
def IND.unary {R T : S.Name} (A : S.Attr R) (B : S.Attr T) : IND S :=
  ⟨R, T, 1, ⟨fun _ => A, fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ => B, fun _ _ _ => Subsingleton.elim _ _⟩⟩

/-- **Row form of a unary inclusion dependency.** An instance satisfies $R[A] \subseteq T[B]$
exactly when the $A$-value of every row of $R$ is the $B$-value of some row of $T$. -/
theorem IND.unary_holdsIn_iff {R T : S.Name} (A : S.Attr R) (B : S.Attr T)
    (I : S.Instance V) :
    (IND.unary A B).HoldsIn I ↔ ∀ t ∈ I R, ∃ s ∈ I T, t A = s B := by
  rw [IND.holdsIn_iff_exists_row]
  constructor
  · intro h t ht
    obtain ⟨s, hs, he⟩ := h t ht
    exact ⟨s, hs, he (0 : Fin 1)⟩
  · intro h t ht
    obtain ⟨s, hs, he⟩ := h t ht
    exact ⟨s, hs, fun _ => he⟩

/-- If `a → b` holds in a finite relation, the pairs of `a`- and `b`-values are determined by
their first components. -/
private theorem injOn_fst_of_fd {X : Type*} [DecidableEq V] (r : Finset (X → V)) (a b : X)
    (h : ∀ t ∈ r, ∀ u ∈ r, t a = u a → t b = u b) :
    Set.InjOn Prod.fst (↑(r.image fun t => (t a, t b)) : Set (V × V)) := by
  intro x hx y hy hxy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact Prod.ext hxy (h t ht u hu hxy)

/-- If `a → b` holds in a finite relation, it has at most as many `b`-values as `a`-values. -/
private theorem card_image_le_of_fd {X : Type*} [DecidableEq V] (r : Finset (X → V)) (a b : X)
    (h : ∀ t ∈ r, ∀ u ∈ r, t a = u a → t b = u b) :
    (r.image fun t => t b).card ≤ (r.image fun t => t a).card := by
  have hsnd : (r.image fun t => (t a, t b)).image Prod.snd = r.image fun t => t b :=
    Finset.image_image
  have hfst : (r.image fun t => (t a, t b)).image Prod.fst = r.image fun t => t a :=
    Finset.image_image
  rw [← hsnd, ← hfst, Finset.card_image_of_injOn (injOn_fst_of_fd r a b h)]
  exact Finset.card_image_le

/-- If `a → b` holds in a finite relation with as many `b`-values as `a`-values, then `b → a`
holds too. -/
private theorem fd_reverse_of_card_eq {X : Type*} [DecidableEq V] (r : Finset (X → V))
    (a b : X) (h : ∀ t ∈ r, ∀ u ∈ r, t a = u a → t b = u b)
    (hc : (r.image fun t => t b).card = (r.image fun t => t a).card) :
    ∀ t ∈ r, ∀ u ∈ r, t b = u b → t a = u a := by
  intro t ht u hu htu
  have hsnd : (r.image fun w => (w a, w b)).image Prod.snd = r.image fun w => w b :=
    Finset.image_image
  have hfst : (r.image fun w => (w a, w b)).image Prod.fst = r.image fun w => w a :=
    Finset.image_image
  have hcard : ((r.image fun w => (w a, w b)).image Prod.snd).card =
      (r.image fun w => (w a, w b)).card := by
    rw [hsnd, hc, ← hfst]
    exact Finset.card_image_of_injOn (injOn_fst_of_fd r a b h)
  have hpair := Finset.injOn_of_card_image_eq hcard
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ht))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu)) htu
  exact congrArg Prod.fst hpair

/-- A function to `ℕ` that weakly decreases along a permutation of a finite type is invariant
under it. -/
private theorem eq_of_le_comp_perm {ι : Type*} [Finite ι] (σ : ι ≃ ι)
    (f : ι → ℕ) (hle : ∀ i, f (σ i) ≤ f i) (i : ι) : f (σ i) = f i := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm (hle i) ?_
  have hsub : (Finset.univ.filter fun j => f i ≤ f j).image σ.symm ⊆
      Finset.univ.filter fun j => f i ≤ f j := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hm).2 ?_⟩
    have h := hle (σ.symm m)
    rwa [Equiv.apply_symm_apply] at h
  have heq := Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_of_injective _ σ.symm.injective).ge
  have hi : i ∈ (Finset.univ.filter fun j => f i ≤ f j).image σ.symm := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  obtain ⟨m, hm, hmi⟩ := Finset.mem_image.mp hi
  have hm' : m = σ i := by
    rw [← hmi, Equiv.apply_symm_apply]
  rw [hm'] at hm
  exact (Finset.mem_filter.mp hm).2

/-- **Soundness of the cycle rules on finite instances.** Let $\sigma$ be a permutation of a
finite index type, and for each index $i$ let $A_i$ and $B_i$ be attributes of a relation
$R_i$. If a finite instance satisfies $R_i : A_i \to B_i$ and
$R_{\sigma(i)}[A_{\sigma(i)}] \subseteq R_i[B_i]$ for every $i$, then it also satisfies
$R_i : B_i \to A_i$ and $R_i[B_i] \subseteq R_{\sigma(i)}[A_{\sigma(i)}]$ for every $i$.
Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, §9.4, the cycle rules (C),
pp. 210–211, which take $\sigma$ to be the single cycle $i \mapsto i + 1$ on $1, \ldots, n$;
an arbitrary permutation of a finite index type is derived here. -/
theorem IND.cycle_sound_of_finite {ι : Type*} [Finite ι] (σ : ι ≃ ι) (R : ι → S.Name)
    (A B : (i : ι) → S.Attr (R i)) {I : S.Instance V} (hfin : I.IsFinite)
    (hfd : ∀ i, (⟨{A i}, {B i}⟩ : FD (S.Attr (R i))).HoldsIn (I (R i)))
    (hind : ∀ i, (IND.unary (A (σ i)) (B i)).HoldsIn I) :
    (∀ i, (⟨{B i}, {A i}⟩ : FD (S.Attr (R i))).HoldsIn (I (R i))) ∧
      ∀ i, (IND.unary (B i) (A (σ i))).HoldsIn I := by
  classical
  cases nonempty_fintype ι
  have hrow (i : ι) (t : S.Attr (R i) → V) : t ∈ (hfin (R i)).toFinset ↔ t ∈ I (R i) :=
    (hfin (R i)).mem_toFinset
  have hfd' (i : ι) : ∀ t ∈ (hfin (R i)).toFinset, ∀ u ∈ (hfin (R i)).toFinset,
      t (A i) = u (A i) → t (B i) = u (B i) := by
    intro t ht u hu htu
    refine hfd i t ((hrow i t).mp ht) u ((hrow i u).mp hu) ?_ (B i) (Finset.mem_singleton_self _)
    intro c hc
    obtain rfl := Finset.mem_singleton.mp hc
    exact htu
  have hle₁ (i : ι) : ((hfin (R i)).toFinset.image fun t => t (B i)).card ≤
      ((hfin (R i)).toFinset.image fun t => t (A i)).card :=
    card_image_le_of_fd _ _ _ (hfd' i)
  have hsub (i : ι) : ((hfin (R (σ i))).toFinset.image fun t => t (A (σ i))) ⊆
      (hfin (R i)).toFinset.image fun t => t (B i) := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨s, hs, hts⟩ := (IND.unary_holdsIn_iff _ _ I).mp (hind i) t ((hrow (σ i) t).mp ht)
    exact Finset.mem_image.mpr ⟨s, (hrow i s).mpr hs, hts.symm⟩
  have hA (i : ι) : ((hfin (R (σ i))).toFinset.image fun t => t (A (σ i))).card =
      ((hfin (R i)).toFinset.image fun t => t (A i)).card :=
    eq_of_le_comp_perm σ (fun i => ((hfin (R i)).toFinset.image fun t => t (A i)).card)
      (fun i => (Finset.card_le_card (hsub i)).trans (hle₁ i)) i
  have hBA (i : ι) : ((hfin (R i)).toFinset.image fun t => t (B i)).card =
      ((hfin (R i)).toFinset.image fun t => t (A i)).card :=
    le_antisymm (hle₁ i) ((hA i).symm.le.trans (Finset.card_le_card (hsub i)))
  refine ⟨fun i => ?_, fun i => ?_⟩
  · intro t ht u hu hag a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact fd_reverse_of_card_eq _ _ _ (hfd' i) (hBA i) t ((hrow i t).mpr ht) u
      ((hrow i u).mpr hu) (hag (B i) (Finset.mem_singleton_self _))
  · rw [IND.unary_holdsIn_iff]
    intro s hs
    have hmem : s (B i) ∈ (hfin (R (σ i))).toFinset.image fun t => t (A (σ i)) := by
      rw [Finset.eq_of_subset_of_card_le (hsub i) ((hA i).trans (hBA i).symm).ge]
      exact Finset.mem_image.mpr ⟨s, (hrow i s).mpr hs, rfl⟩
    obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hmem
    exact ⟨t, (hrow (σ i) t).mp ht, hts.symm⟩

/-- **Finite implication does not give unrestricted implication.**
Over $\mathbb{N}$, some finite set of functional and inclusion dependencies on a schema finitely
implies a dependency that it does not imply without restriction; compare
`finitelyImplies_of_implies`. -/
theorem Dependency.exists_finitelyImplies_not_implies :
    ∃ (S : RelationalSchema.{0, 0}) (F : Set (Dependency S)) (d : Dependency S),
      F.Finite ∧ FinitelyImplies ℕ F d ∧ ¬ Implies ℕ F d := by
  exact ⟨FiniteImplication.schema, FiniteImplication.deps,
    Dependency.inclusion FiniteImplication.indBA, (Set.finite_singleton _).insert _,
    FiniteImplication.finitelyImplies_indBA ℕ, FiniteImplication.not_implies_indBA⟩

end Cslib.Databases
