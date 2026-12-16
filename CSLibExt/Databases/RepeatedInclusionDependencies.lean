/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencies
public import Mathlib.Data.Finset.Sort

/-!
# Inclusion dependencies with repeated attributes

A repeats-permitted inclusion dependency (rind) has the shape of an inclusion dependency
`R[A₁, …, Aₘ] ⊆ S[B₁, …, Bₘ]`, except that each attribute sequence may repeat attributes.
If a set of ordinary inclusion dependencies implies a rind over an infinite value type, then
the rind has the same repetition pattern on both sides, and it is equivalent, over every value
type, to the ordinary inclusion dependency that keeps one position for each attribute on the
left.

## Main declarations

* `sequenceProjection`: projection of a set of rows onto a sequence of attributes that may
  repeat.
* `RIND`, `RIND.HoldsIn`: syntax and satisfaction of a rind.
* `RIND.ImpliedBy`: implication of a rind by a set of inclusion dependencies, over one value type.
* `RIND.SamePattern`: two positions repeat on the left exactly when they repeat on the right.
* `RIND.toIND`: the ordinary inclusion dependency kept at the first occurrence of each left
  attribute, for a rind with the same pattern on both sides.
* `RIND.exists_ind_equiv_of_impliedBy`: a rind implied by inclusion dependencies over an infinite
  value type is equivalent to an inclusion dependency.

## Implementation notes

The counter-model behind `RIND.samePattern_of_impliedBy` is our own: every relation holds all
injective rows. It satisfies every inclusion dependency when the value type is infinite, and in
it a rind holds only when its two sides repeat at the same positions.

## References

* [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (p. 192,
  projection onto a sequence of attributes; Definition 9.1.1, p. 193; Exercise 9.4,
  p. 212)][abiteboul1995foundations].
-/

@[expose] public section

namespace Cslib.Databases

universe w

variable {S : RelationalSchema} {V : Type*}

/-- **Projection onto a sequence of attributes.** Let $A$ be a set of attributes, $V$ a set of
values, $k \in \mathbb N$ and $c_1, \dots, c_k \in A$ attributes, repeats allowed. The projection of
a set $r$ of rows $t : A \to V$ onto the sequence $(c_1, \dots, c_k)$ is the set of the tuples
$(t(c_1), \dots, t(c_k))$ for $t \in r$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(p. 192)][abiteboul1995foundations]. -/
def sequenceProjection {A : Type*} {k : ℕ} (cols : Fin k → A) (r : Set (A → V)) :
    Set (Fin k → V) := (fun t => t ∘ cols) '' r

/-- **Ordered projection is a sequence projection.** For distinct attributes $c_1, \dots, c_k$ of a
set $A$ and a set $r$ of rows $t : A \to V$, the ordered projection of $r$ onto $(c_1, \dots, c_k)$
equals its projection onto the sequence $(c_1, \dots, c_k)$: both are the set of the tuples
$(t(c_1), \dots, t(c_k))$ for $t \in r$.

Source: derived here. -/
theorem orderedProjection_eq_sequenceProjection {A : Type*} {k : ℕ} (cols : Fin k ↪ A)
    (r : Set (A → V)) : orderedProjection cols r = sequenceProjection cols r := rfl

/-- **Repeats-permitted inclusion dependency (rind).** A rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$ on a relational schema consists of relation names
$R$ and $T$ (possibly equal), a common length $k \in \mathbb N$, a sequence $A_1, \dots, A_k$ of
attributes of $R$ and a sequence $B_1, \dots, B_k$ of attributes of $T$. Unlike in an inclusion
dependency, either sequence may repeat attributes.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Exercise 9.4, p. 212)][abiteboul1995foundations]. -/
structure RIND (S : RelationalSchema) where
  /-- Relation from which projected rows must be matched. -/
  source : S.Name
  /-- Relation in which to find the matching rows. -/
  target : S.Name
  /-- Common length of the two attribute sequences. -/
  arity : ℕ
  /-- Source attributes, repeats allowed. -/
  lhs : Fin arity → S.Attr source
  /-- Target attributes, repeats allowed. -/
  rhs : Fin arity → S.Attr target

/-- **Satisfaction of a rind.** An instance $I$ over a set $V$ of values assigns to each relation
name $R$ a set $I(R)$ of rows, finite or infinite. It satisfies the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$ when the projection of $I(R)$ onto the sequence
$(A_1, \dots, A_k)$ is contained in the projection of $I(T)$ onto the sequence $(B_1, \dots, B_k)$.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Exercise 9.4, p. 212)][abiteboul1995foundations]. -/
def RIND.HoldsIn (σ : RIND S) (I : S.Instance V) : Prop :=
  sequenceProjection σ.lhs (I σ.source) ⊆ sequenceProjection σ.rhs (I σ.target)

/-- **A witness row for each source row.** An instance $I$ satisfies the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$ if and only if for every row $t \in I(R)$ some row
$s \in I(T)$ has $t(A_i) = s(B_i)$ for every $i \in \{1, \dots, k\}$.

Source: derived here, from the definition of rinds in [S. Abiteboul, R. Hull and V. Vianu,
*Foundations of Databases*, Addison-Wesley, 1995 (Exercise 9.4, p. 212)][abiteboul1995foundations].
-/
theorem RIND.holdsIn_iff_exists_row (σ : RIND S) (I : S.Instance V) :
    σ.HoldsIn I ↔ ∀ t ∈ I σ.source, ∃ s ∈ I σ.target, ∀ i, t (σ.lhs i) = s (σ.rhs i) := by
  constructor
  · intro h t ht
    obtain ⟨s, hs, he⟩ := h ⟨t, ht, rfl⟩
    exact ⟨s, hs, fun i => congrFun he.symm i⟩
  · rintro h _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, he⟩ := h t ht
    exact ⟨s, hs, funext fun i => (he i).symm⟩

/-- **An inclusion dependency as a rind.** The inclusion dependency
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$, whose two sequences repeat no attribute, read as
the rind with the same relation names and the same two sequences.

Source: derived here; inclusion dependencies and rinds are defined in [S. Abiteboul, R. Hull and
V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (Definition 9.1.1, p. 193, and
Exercise 9.4, p. 212)][abiteboul1995foundations]. -/
def IND.toRIND (d : IND S) : RIND S := ⟨d.source, d.target, d.arity, d.lhs, d.rhs⟩

/-- **An inclusion dependency and its rind hold in the same instances.** For every inclusion
dependency $d$ and every instance $I$, the instance $I$ satisfies $d$ read as a rind if and only if
it satisfies $d$.

Source: derived here. -/
@[simp] theorem IND.toRIND_holdsIn_iff (d : IND S) (I : S.Instance V) :
    d.toRIND.HoldsIn I ↔ d.HoldsIn I := Iff.rfl

/-- **Implication of a rind by inclusion dependencies.** Let $V$ be a set of values, $F$ a set of
inclusion dependencies and $\sigma$ a rind. Then $F$ implies $\sigma$ over $V$ when every instance
over $V$, finite or infinite, that satisfies every member of $F$ also satisfies $\sigma$.

Source: derived here; compare the implication in [S. Abiteboul, R. Hull and V. Vianu, *Foundations
of Databases*, Addison-Wesley, 1995 (Exercise 9.4(a), p. 212)][abiteboul1995foundations]. -/
def RIND.ImpliedBy (V : Type*) (F : Set (IND S)) (σ : RIND S) : Prop :=
  ∀ I : S.Instance V, (∀ d ∈ F, d.HoldsIn I) → σ.HoldsIn I

/-- **Same repetition pattern.** The rind $R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$ has the
same repetition pattern on both sides when, for all $i, j \in \{1, \dots, k\}$, $A_i = A_j$ if and
only if $B_i = B_j$.

Source: derived here. -/
def RIND.SamePattern (σ : RIND S) : Prop :=
  ∀ i j, σ.lhs i = σ.lhs j ↔ σ.rhs i = σ.rhs j

/-- **An inclusion dependency has the same pattern on both sides.** For every inclusion dependency
$d$, the rind $d$ has the same repetition pattern on both sides, since neither of its two sequences
repeats an attribute.

Source: derived here. -/
theorem IND.toRIND_samePattern (d : IND S) : d.toRIND.SamePattern := fun i j => by
  change d.lhs i = d.lhs j ↔ d.rhs i = d.rhs j
  exact d.lhs.injective.eq_iff.trans d.rhs.injective.eq_iff.symm

/-- **All injective rows.** For a relational schema and a set $V$ of values, the instance of all
injective rows assigns to each relation name $R$ the set of all rows $t$ from the attributes of $R$
to $V$ with $t(a) \ne t(b)$ for all distinct attributes $a \ne b$ of $R$.

Source: derived here. -/
def RelationalSchema.injectiveRows (S : RelationalSchema) (V : Type*) : S.Instance V :=
  fun _ => {t | Function.Injective t}

/-- A finite type embeds into the complement of any finite set of an infinite type. -/
private theorem exists_injective_avoid {A : Type*} [Finite A] [Infinite V] {F : Set V}
    (hF : F.Finite) : ∃ e : A → V, Function.Injective e ∧ ∀ a, e a ∉ F := by
  have : Infinite (Fᶜ : Set V) := hF.infinite_compl.to_subtype
  obtain ⟨n, ⟨eA⟩⟩ := Finite.exists_equiv_fin A
  let g : A ↪ (Fᶜ : Set V) :=
    eA.toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  exact ⟨fun a => (g a : V), Subtype.val_injective.comp g.injective, fun a => (g a).property⟩

/-- **All injective rows satisfy every inclusion dependency.** Let $V$ be an infinite set of values.
Then the instance of all injective rows over $V$ satisfies every inclusion dependency of the schema,
each of whose relations has finitely many attributes.

Source: derived here. -/
theorem IND.holdsIn_injectiveRows [Infinite V] (d : IND S) :
    d.HoldsIn (S.injectiveRows V) := by
  rw [d.holdsIn_iff_exists_row]
  intro t (ht : Function.Injective t)
  obtain ⟨e, he, hfresh⟩ :=
    exists_injective_avoid (A := S.Attr d.target) (Set.finite_range t)
  let s : S.Attr d.target → V := Function.extend d.rhs (t ∘ d.lhs) e
  have hs : ∀ i, s (d.rhs i) = t (d.lhs i) := d.rhs.injective.extend_apply _ _
  have hout : ∀ b, (¬ ∃ i, d.rhs i = b) → s b = e b := fun b h => Function.extend_apply' _ _ _ h
  refine ⟨s, ?_, fun i => (hs i).symm⟩
  intro b₁ b₂ hb
  by_cases h₁ : ∃ i, d.rhs i = b₁ <;> by_cases h₂ : ∃ i, d.rhs i = b₂
  · obtain ⟨i, rfl⟩ := h₁
    obtain ⟨j, rfl⟩ := h₂
    rw [hs, hs] at hb
    rw [d.lhs.injective (ht hb)]
  · obtain ⟨i, rfl⟩ := h₁
    rw [hs, hout _ h₂] at hb
    exact (hfresh b₂ ⟨_, hb⟩).elim
  · obtain ⟨j, rfl⟩ := h₂
    rw [hs, hout _ h₁] at hb
    exact (hfresh b₁ ⟨_, hb.symm⟩).elim
  · rw [hout _ h₁, hout _ h₂] at hb
    exact he hb

/-- **An implied rind repeats at the same positions on both sides.** Let $V$ be an infinite set of
values, $F$ a set of inclusion dependencies and $\sigma$ the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$. If $F$ implies $\sigma$ over $V$, then $\sigma$
has the same repetition pattern on both sides: for all $i, j \in \{1, \dots, k\}$, $A_i = A_j$ if
and only if $B_i = B_j$.

Source: derived here, for [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*,
Addison-Wesley, 1995 (Exercise 9.4(a), p. 212)][abiteboul1995foundations]. -/
theorem RIND.samePattern_of_impliedBy [Infinite V] {F : Set (IND S)} {σ : RIND S}
    (h : σ.ImpliedBy V F) : σ.SamePattern := by
  have hrow := (σ.holdsIn_iff_exists_row _).1
    (h (S.injectiveRows V) fun d _ => d.holdsIn_injectiveRows)
  obtain ⟨e, he, -⟩ := exists_injective_avoid (A := S.Attr σ.source) (V := V) Set.finite_empty
  obtain ⟨s, (hs : Function.Injective s), hes⟩ := hrow e he
  intro i j
  constructor
  · intro hij
    apply hs
    rw [← hes, ← hes, hij]
  · intro hij
    apply he
    rw [hes, hes, hij]

open scoped Classical in
/-- **First positions of the left attributes.** For the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$, the first positions are the
$i \in \{1, \dots, k\}$ such that $i \le j$ for every $j$ with $A_j = A_i$.

Source: derived here. -/
noncomputable def RIND.firstPositions (σ : RIND S) : Finset (Fin σ.arity) :=
  Finset.univ.filter fun i => ∀ j, σ.lhs j = σ.lhs i → i ≤ j

/-- **Membership in the first positions.** For the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$, a position $i \in \{1, \dots, k\}$ is a first
position if and only if $i \le j$ for every position $j$ with $A_j = A_i$.

Source: derived here. -/
theorem RIND.mem_firstPositions {σ : RIND S} {i : Fin σ.arity} :
    i ∈ σ.firstPositions ↔ ∀ j, σ.lhs j = σ.lhs i → i ≤ j := by
  classical
  simp [firstPositions]

/-- **Every position shares its left attribute with a first position.** For the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$ and every $i \in \{1, \dots, k\}$, some first
position $i_0$ has $A_{i_0} = A_i$.

Source: derived here. -/
theorem RIND.exists_mem_firstPositions (σ : RIND S) (i : Fin σ.arity) :
    ∃ i₀ ∈ σ.firstPositions, σ.lhs i₀ = σ.lhs i := by
  classical
  let C := Finset.univ.filter fun j => σ.lhs j = σ.lhs i
  have hC : C.Nonempty := ⟨i, by simp [C]⟩
  have hmin : σ.lhs (C.min' hC) = σ.lhs i := by
    simpa [C] using C.min'_mem hC
  refine ⟨C.min' hC, mem_firstPositions.2 fun j hj => C.min'_le j ?_, hmin⟩
  simpa [C, hmin] using hj

/-- **First positions carry distinct left attributes.** For the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$, if $i$ and $j$ are first positions with
$A_i = A_j$, then $i = j$.

Source: derived here. -/
theorem RIND.eq_of_mem_firstPositions {σ : RIND S} {i j : Fin σ.arity}
    (hi : i ∈ σ.firstPositions) (hj : j ∈ σ.firstPositions) (h : σ.lhs i = σ.lhs j) : i = j :=
  le_antisymm (mem_firstPositions.1 hi j h.symm) (mem_firstPositions.1 hj i h)

/-- **The first positions in increasing order.** For a rind of length $k$ whose first positions
are $p_1 < \dots < p_m$, the map $\ell \mapsto p_\ell$ from $\{1, \dots, m\}$ to the positions
$\{1, \dots, k\}$.

Source: derived here. -/
noncomputable def RIND.firstPositionsEmb (σ : RIND S) : Fin σ.firstPositions.card ↪ Fin σ.arity :=
  (σ.firstPositions.orderEmbOfFin rfl).toEmbedding

/-- **The listed positions are first positions.** For a rind whose first positions in increasing
order are $p_1 < \dots < p_m$, each $p_\ell$ is a first position.

Source: derived here. -/
theorem RIND.firstPositionsEmb_mem (σ : RIND S) (p : Fin σ.firstPositions.card) :
    σ.firstPositionsEmb p ∈ σ.firstPositions :=
  σ.firstPositions.orderEmbOfFin_mem rfl p

/-- **The inclusion dependency of a rind.** Let $\sigma$ be the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$, with the same repetition pattern on both sides,
and let $p_1 < \dots < p_m$ be its first positions. The inclusion dependency of $\sigma$ is
$R[A_{p_1}, \dots, A_{p_m}] \subseteq T[B_{p_1}, \dots, B_{p_m}]$; neither of its two sequences
repeats an attribute.

Source: derived here. -/
noncomputable def RIND.toIND (σ : RIND S) (h : σ.SamePattern) : IND S where
  source := σ.source
  target := σ.target
  arity := σ.firstPositions.card
  lhs := ⟨fun p => σ.lhs (σ.firstPositionsEmb p), fun p q hpq =>
    σ.firstPositionsEmb.injective <|
      eq_of_mem_firstPositions (σ.firstPositionsEmb_mem p) (σ.firstPositionsEmb_mem q) hpq⟩
  rhs := ⟨fun p => σ.rhs (σ.firstPositionsEmb p), fun p q hpq =>
    σ.firstPositionsEmb.injective <|
      eq_of_mem_firstPositions (σ.firstPositionsEmb_mem p) (σ.firstPositionsEmb_mem q)
        ((h _ _).2 hpq)⟩

/-- **The inclusion dependency of a rind reads from its source.** For a rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$ with the same repetition pattern on both sides,
the left relation of its inclusion dependency is $R$.

Source: derived here. -/
@[simp] theorem RIND.toIND_source (σ : RIND S) (h : σ.SamePattern) :
    (σ.toIND h).source = σ.source := rfl

/-- **The inclusion dependency of a rind reads into its target.** For a rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$ with the same repetition pattern on both sides,
the right relation of its inclusion dependency is $T$.

Source: derived here. -/
@[simp] theorem RIND.toIND_target (σ : RIND S) (h : σ.SamePattern) :
    (σ.toIND h).target = σ.target := rfl

/-- **A rind with the same pattern on both sides is equivalent to its inclusion dependency.** Let
$\sigma$ be a rind with the same repetition pattern on both sides. Then for every set $W$ of values
and every instance $I$ over $W$, the instance $I$ satisfies the inclusion dependency obtained by
retaining, on both sides, the first occurrence positions of the left attributes of $\sigma$ if and
only if it satisfies $\sigma$.

Source: derived here. -/
theorem RIND.toIND_holdsIn_iff (σ : RIND S) (h : σ.SamePattern) {W : Type*}
    (I : S.Instance W) : (σ.toIND h).HoldsIn I ↔ σ.HoldsIn I := by
  rw [IND.holdsIn_iff_exists_row, σ.holdsIn_iff_exists_row]
  constructor
  · intro hd t ht
    obtain ⟨s, hs, he⟩ := hd t ht
    refine ⟨s, hs, fun i => ?_⟩
    obtain ⟨i₀, hi₀, hlhs⟩ := σ.exists_mem_firstPositions i
    have hrhs : σ.rhs i₀ = σ.rhs i := (h i₀ i).1 hlhs
    have hrange : i₀ ∈ Set.range σ.firstPositionsEmb := by
      rw [firstPositionsEmb, RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
      exact hi₀
    obtain ⟨p, rfl⟩ := hrange
    rw [← hlhs, ← hrhs]
    exact he p
  · intro hσ t ht
    obtain ⟨s, hs, he⟩ := hσ t ht
    exact ⟨s, hs, fun p => he (σ.firstPositionsEmb p)⟩

/-- **An implied rind is equivalent to an inclusion dependency.** Let $V$ be an infinite set of
values, $F$ a set of inclusion dependencies and $\sigma$ the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$. If $F$ implies $\sigma$ over $V$, on all
instances, finite or infinite, then some inclusion dependency from $R$ to $T$ is satisfied by
exactly the instances that satisfy $\sigma$, over every set $W$ of values (the sets $W$ range over
one universe of types, of any level).

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Exercise 9.4(a), p. 212)][abiteboul1995foundations]; the formulation with implication over all
instances, finite or infinite, over an arbitrary infinite set of values, with equivalence over every
set of values, is derived here. -/
theorem RIND.exists_ind_equiv_of_impliedBy [Infinite V] {F : Set (IND S)} {σ : RIND S}
    (h : σ.ImpliedBy V F) :
    ∃ d : IND S, d.source = σ.source ∧ d.target = σ.target ∧
      ∀ (W : Type w) (I : S.Instance W), d.HoldsIn I ↔ σ.HoldsIn I :=
  have hp := samePattern_of_impliedBy h
  ⟨σ.toIND hp, rfl, rfl, fun _ I => σ.toIND_holdsIn_iff hp I⟩

/-- **An implied rind is equivalent to an inclusion dependency, over every set of values.** Let $F$
be a set of inclusion dependencies and $\sigma$ the rind
$R[A_1, \dots, A_k] \subseteq T[B_1, \dots, B_k]$. If $F$ implies $\sigma$ over every set $V$ of
values of the lowest universe of types, on all instances, finite or infinite, then some inclusion
dependency from $R$ to $T$ is satisfied by exactly the instances that satisfy $\sigma$, over every
set $W$ of values (the sets $W$ range over one universe of types, of any level).

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(Exercise 9.4(a), p. 212)][abiteboul1995foundations]; the formulation with implication over all
instances, finite or infinite, over every set of values, with equivalence over every set of values,
is derived here. -/
theorem RIND.exists_ind_equiv_of_forall_impliedBy {F : Set (IND S)} {σ : RIND S}
    (h : ∀ V : Type, σ.ImpliedBy V F) :
    ∃ d : IND S, d.source = σ.source ∧ d.target = σ.target ∧
      ∀ (W : Type w) (I : S.Instance W), d.HoldsIn I ↔ σ.HoldsIn I :=
  exists_ind_equiv_of_impliedBy (h ℕ)

end Cslib.Databases
