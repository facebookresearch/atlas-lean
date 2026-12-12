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

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  p. 192 (projection onto a sequence of attributes), Definition 9.1.1, p. 193, and
  Exercise 9.4, p. 212.
-/

@[expose] public section

namespace Cslib.Databases

universe w

variable {S : RelationalSchema} {V : Type*}

/-- **Projection onto a sequence of attributes.**
Read each row at the positions of a sequence of $k$ attributes, in order; the sequence may
repeat attributes. The result is a set of functions on the $k$ positions. Compare Abiteboul,
Hull and Vianu, *Foundations of Databases*, p. 192. -/
def sequenceProjection {A : Type*} {k : ℕ} (cols : Fin k → A) (r : Set (A → V)) :
    Set (Fin k → V) := (fun t => t ∘ cols) '' r

/-- The ordered projection onto distinct attributes is the sequence projection onto the
underlying sequence. -/
theorem orderedProjection_eq_sequenceProjection {A : Type*} {k : ℕ} (cols : Fin k ↪ A)
    (r : Set (A → V)) : orderedProjection cols r = sequenceProjection cols r := rfl

/-- **Repeats-permitted inclusion dependency (rind).**
A rind on a schema consists of relation names $R, S$ (possibly equal), a common arity $k$,
and two sequences of $k$ attributes, one of $R$ and one of $S$. Unlike `IND`, either sequence
may repeat attributes. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
Exercise 9.4, p. 212. -/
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

/-- **Satisfaction of a rind.**
An instance satisfies $R[A_1,\ldots,A_k] \subseteq S[B_1,\ldots,B_k]$ when the projection of
the extent of $R$ on the sequence $A_1,\ldots,A_k$ is a subset of the projection of the extent
of $S$ on $B_1,\ldots,B_k$. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
Exercise 9.4, p. 212. -/
def RIND.HoldsIn (σ : RIND S) (I : S.Instance V) : Prop :=
  sequenceProjection σ.lhs (I σ.source) ⊆ sequenceProjection σ.rhs (I σ.target)

/-- **A witness row for each source row.**
A rind holds exactly when every source row has one target row agreeing with it at all
corresponding positions. -/
theorem RIND.holdsIn_iff_exists_row (σ : RIND S) (I : S.Instance V) :
    σ.HoldsIn I ↔ ∀ t ∈ I σ.source, ∃ s ∈ I σ.target, ∀ i, t (σ.lhs i) = s (σ.rhs i) := by
  constructor
  · intro h t ht
    obtain ⟨s, hs, he⟩ := h ⟨t, ht, rfl⟩
    exact ⟨s, hs, fun i => congrFun he.symm i⟩
  · rintro h _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, he⟩ := h t ht
    exact ⟨s, hs, funext fun i => (he i).symm⟩

/-- **An inclusion dependency as a rind.** Forget that the two attribute sequences are
without repetition. -/
def IND.toRIND (d : IND S) : RIND S := ⟨d.source, d.target, d.arity, d.lhs, d.rhs⟩

/-- An inclusion dependency and its rind hold in the same instances. -/
@[simp] theorem IND.toRIND_holdsIn_iff (d : IND S) (I : S.Instance V) :
    d.toRIND.HoldsIn I ↔ d.HoldsIn I := Iff.rfl

/-- **Implication of a rind by inclusion dependencies.**
Over a fixed value type $V$, a set $F$ of inclusion dependencies implies a rind when every
instance over $V$ satisfying every member of $F$ satisfies the rind. Extents may be infinite. -/
def RIND.ImpliedBy (V : Type*) (F : Set (IND S)) (σ : RIND S) : Prop :=
  ∀ I : S.Instance V, (∀ d ∈ F, d.HoldsIn I) → σ.HoldsIn I

/-- **Same repetition pattern.**
Two positions carry equal attributes on the left exactly when they carry equal attributes on
the right. -/
def RIND.SamePattern (σ : RIND S) : Prop :=
  ∀ i j, σ.lhs i = σ.lhs j ↔ σ.rhs i = σ.rhs j

/-- An inclusion dependency repeats no attribute on either side, so its rind has the same
pattern on both sides. -/
theorem IND.toRIND_samePattern (d : IND S) : d.toRIND.SamePattern := fun i j => by
  change d.lhs i = d.lhs j ↔ d.rhs i = d.rhs j
  exact d.lhs.injective.eq_iff.trans d.rhs.injective.eq_iff.symm

/-- **All injective rows.**
The instance whose every relation holds all rows that take distinct values at distinct
attributes. -/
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

/-- **All injective rows satisfy every inclusion dependency.**
Over an infinite value type, the instance of all injective rows satisfies every inclusion
dependency. -/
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

/-- **An implied rind repeats at the same positions on both sides.**
Over an infinite value type, if a set of inclusion dependencies implies a rind, then two
positions carry equal attributes on the left exactly when they carry equal attributes on the
right. -/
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
/-- **First positions of the left attributes.**
The positions $i$ such that no earlier position carries the same left attribute as $i$. -/
noncomputable def RIND.firstPositions (σ : RIND S) : Finset (Fin σ.arity) :=
  Finset.univ.filter fun i => ∀ j, σ.lhs j = σ.lhs i → i ≤ j

/-- A position is a first position exactly when every position with the same left attribute
comes no earlier. -/
theorem RIND.mem_firstPositions {σ : RIND S} {i : Fin σ.arity} :
    i ∈ σ.firstPositions ↔ ∀ j, σ.lhs j = σ.lhs i → i ≤ j := by
  classical
  simp [firstPositions]

/-- Every position carries the same left attribute as some first position. -/
theorem RIND.exists_mem_firstPositions (σ : RIND S) (i : Fin σ.arity) :
    ∃ i₀ ∈ σ.firstPositions, σ.lhs i₀ = σ.lhs i := by
  classical
  let C := Finset.univ.filter fun j => σ.lhs j = σ.lhs i
  have hC : C.Nonempty := ⟨i, by simp [C]⟩
  have hmin : σ.lhs (C.min' hC) = σ.lhs i := by
    simpa [C] using C.min'_mem hC
  refine ⟨C.min' hC, mem_firstPositions.2 fun j hj => C.min'_le j ?_, hmin⟩
  simpa [C, hmin] using hj

/-- Two first positions with the same left attribute are equal. -/
theorem RIND.eq_of_mem_firstPositions {σ : RIND S} {i j : Fin σ.arity}
    (hi : i ∈ σ.firstPositions) (hj : j ∈ σ.firstPositions) (h : σ.lhs i = σ.lhs j) : i = j :=
  le_antisymm (mem_firstPositions.1 hi j h.symm) (mem_firstPositions.1 hj i h)

/-- The first positions in increasing order. -/
noncomputable def RIND.firstPositionsEmb (σ : RIND S) : Fin σ.firstPositions.card ↪ Fin σ.arity :=
  (σ.firstPositions.orderEmbOfFin rfl).toEmbedding

/-- Each position listed by `firstPositionsEmb` is a first position. -/
theorem RIND.firstPositionsEmb_mem (σ : RIND S) (p : Fin σ.firstPositions.card) :
    σ.firstPositionsEmb p ∈ σ.firstPositions :=
  σ.firstPositions.orderEmbOfFin_mem rfl p

/-- **The inclusion dependency of a rind.**
For a rind whose two sides repeat at the same positions, keep only the first position of each
left attribute, in increasing order, on both sides. Both kept sequences are then without
repetition. -/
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

/-- The inclusion dependency of a rind reads from the rind's source relation. -/
@[simp] theorem RIND.toIND_source (σ : RIND S) (h : σ.SamePattern) :
    (σ.toIND h).source = σ.source := rfl

/-- The inclusion dependency of a rind reads into the rind's target relation. -/
@[simp] theorem RIND.toIND_target (σ : RIND S) (h : σ.SamePattern) :
    (σ.toIND h).target = σ.target := rfl

/-- **A rind with the same pattern on both sides is equivalent to its inclusion dependency.**
Over any value type, an instance satisfies the rind exactly when it satisfies `σ.toIND h`. -/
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

/-- **An implied rind is equivalent to an inclusion dependency.**
Let $V$ be an infinite value type. If a set $F$ of inclusion dependencies implies a rind
$\sigma$ over $V$ on all instances, finite or infinite, then some inclusion dependency between
the same two relations holds in exactly the same instances as $\sigma$, over every value type
in `Type w`. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 9.4(a),
p. 212; the formulation with implication over all instances, finite or infinite, over an
arbitrary infinite value type, with equivalence over every value type in `Type w`, is derived
here. -/
theorem RIND.exists_ind_equiv_of_impliedBy [Infinite V] {F : Set (IND S)} {σ : RIND S}
    (h : σ.ImpliedBy V F) :
    ∃ d : IND S, d.source = σ.source ∧ d.target = σ.target ∧
      ∀ (W : Type w) (I : S.Instance W), d.HoldsIn I ↔ σ.HoldsIn I :=
  have hp := samePattern_of_impliedBy h
  ⟨σ.toIND hp, rfl, rfl, fun _ I => σ.toIND_holdsIn_iff hp I⟩

/-- **An implied rind is equivalent to an inclusion dependency, over every value type.**
If a set $F$ of inclusion dependencies implies a rind $\sigma$ over every value type in
`Type`, on all instances, finite or infinite, then some inclusion dependency between the same
two relations holds in exactly the same instances as $\sigma$, over every value type in
`Type w`. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 9.4(a),
p. 212; the formulation with implication over all instances, finite or infinite, over every
value type in `Type`, with equivalence over every value type in `Type w`, is derived here. -/
theorem RIND.exists_ind_equiv_of_forall_impliedBy {F : Set (IND S)} {σ : RIND S}
    (h : ∀ V : Type, σ.ImpliedBy V F) :
    ∃ d : IND S, d.source = σ.source ∧ d.target = σ.target ∧
      ∀ (W : Type w) (I : S.Instance W), d.HoldsIn I ↔ σ.HoldsIn I :=
  exists_ind_equiv_of_impliedBy (h ℕ)

end Cslib.Databases
