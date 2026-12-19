/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureDegree
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureSupportProperties

/-!
# Logical operations on failure degrees of arrow diagrams

Let \(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and let \(P,Q\) be
properties of their morphisms. Conjunction combines uniform bounds by maximum;
when both exact failure degrees exist, their maximum is the exact degree of the
conjunction. Disjunction combines bounds by minimum, without asserting a failure
witness: separate failures may occur at different objects.

Universal quantification over properties gives a uniform bound exactly when
all constituent bounds hold at that same degree. An exact failure additionally
requires a constituent with an actual failure at the boundary. Empty property
indexing types and empty source categories remain part of these statements.

Source: derived here.
-/

@[expose] public noncomputable section

universe uK uC vC uD vD

namespace CategoryTheory.FunctorFamily.ArrowFailure

variable {K : Type uK} {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

/-- **Uniform bounds for conjunction.** Let \(C,D\) be categories,
\(\Phi_n:C\to\operatorname{Arr}(D)\) arrow diagrams, and \(P,Q\) morphism
properties on \(D\). A bound for \(P\land Q\) at \(d\) is exactly a bound
for each property at \(d\).

Source: derived here. -/
theorem holdsAbove_and_iff (P Q : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HoldsAbove (fun {X Y : D} (f : X ⟶ Y) => P f ∧ Q f) Φ d ↔
      HoldsAbove P Φ d ∧ HoldsAbove Q Φ d := by
  constructor
  · intro h
    exact ⟨fun n hn X => (h n hn X).1, fun n hn X => (h n hn X).2⟩
  · rintro ⟨hP, hQ⟩ n hn X
    exact ⟨hP n hn X, hQ n hn X⟩

/-- **The maximum of two conjunction bounds.** For arrow diagrams in a category
\(D\), suppose \(P\) holds above \(d\) and \(Q\) holds above \(e\).
Then \(P\land Q\) holds above \(\max(d,e)\). No failure witness is assumed.

Source: derived here. -/
theorem holdsAbove_and_max (P Q : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d e : ℕ)
    (hP : HoldsAbove P Φ d) (hQ : HoldsAbove Q Φ e) :
    HoldsAbove (fun {X Y : D} (f : X ⟶ Y) => P f ∧ Q f) Φ (max d e) :=
  (holdsAbove_and_iff P Q Φ (max d e)).mpr
    ⟨hP.mono (le_max_left d e), hQ.mono (le_max_right d e)⟩

/-- **Exact degree for a conjunction.** Let \(\Phi_n:C\to\operatorname{Arr}(D)\)
be arrow diagrams and \(P,Q\) morphism properties. The conjunction has exact
failure degree \(d\) exactly when one property has an actual last failure there
and the other property has a uniform bound there. Either property may supply it.

Source: derived here. -/
theorem hasDimension_and_iff (P Q : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HasDimension (fun {X Y : D} (f : X ⟶ Y) => P f ∧ Q f) Φ d ↔
      (HasDimension P Φ d ∧ HoldsAbove Q Φ d) ∨
        (HoldsAbove P Φ d ∧ HasDimension Q Φ d) := by
  change (HoldsAbove (fun {X Y : D} (f : X ⟶ Y) => P f ∧ Q f) Φ d ∧
      d ∈ arrowFailureSupport (fun {X Y : D} (f : X ⟶ Y) => P f ∧ Q f) Φ) ↔ _
  rw [holdsAbove_and_iff, arrowFailureSupport_and]
  constructor
  · rintro ⟨⟨hP, hQ⟩, hmem⟩
    rcases hmem with hPmem | hQmem
    · exact Or.inl ⟨⟨hP, hPmem⟩, hQ⟩
    · exact Or.inr ⟨hP, ⟨hQ, hQmem⟩⟩
  · rintro (⟨⟨hP, hmem⟩, hQ⟩ | ⟨hP, ⟨hQ, hmem⟩⟩)
    · exact ⟨⟨hP, hQ⟩, Or.inl hmem⟩
    · exact ⟨⟨hP, hQ⟩, Or.inr hmem⟩

/-- **The maximum of two exact failure degrees.** For arrow diagrams
\(\Phi_n:C\to\operatorname{Arr}(D)\), if \(P\) has exact failure degree \(d\)
and \(Q\) has exact failure degree \(e\), then \(P\land Q\) has exact failure
degree \(\max(d,e)\). The larger boundary supplies the required actual witness.

Source: derived here. -/
theorem hasDimension_and_max (P Q : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d e : ℕ)
    (hP : HasDimension P Φ d) (hQ : HasDimension Q Φ e) :
    HasDimension (fun {X Y : D} (f : X ⟶ Y) => P f ∧ Q f) Φ (max d e) := by
  refine ⟨holdsAbove_and_max P Q Φ d e hP.1 hQ.1, ?_⟩
  rw [arrowFailureSupport_and]
  rcases le_total d e with hde | hed
  · right
    simpa only [max_eq_right hde] using hQ.2
  · left
    simpa only [max_eq_left hed] using hP.2

/-- **The minimum of two disjunction bounds.** Let \(P,Q\) be morphism
properties and \(\Phi_n:C\to\operatorname{Arr}(D)\) arrow diagrams. Bounds
for \(P\) above \(d\) and \(Q\) above \(e\) imply a bound for \(P\lor Q\)
above \(\min(d,e)\). This assertion supplies no common failure witness.

Source: derived here. -/
theorem holdsAbove_or_min (P Q : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d e : ℕ)
    (hP : HoldsAbove P Φ d) (hQ : HoldsAbove Q Φ e) :
    HoldsAbove (fun {X Y : D} (f : X ⟶ Y) => P f ∨ Q f) Φ (min d e) := by
  rcases le_total d e with hde | hed
  · rw [min_eq_left hde]
    intro n hn X
    exact Or.inl (hP n hn X)
  · rw [min_eq_right hed]
    intro n hn X
    exact Or.inr (hQ n hn X)

/-- **Any exact disjunction degree is below both bounds.** For arrow diagrams
and properties \(P,Q\), assume uniform bounds at \(d,e\), respectively.
If the disjunction has exact failure degree \(k\), then \(k\le\min(d,e)\).
The existence of that common boundary witness is an explicit part of the premise.

Source: derived here. -/
theorem hasDimension_or_le_min_of_bounds (P Q : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d e k : ℕ)
    (hP : HoldsAbove P Φ d) (hQ : HoldsAbove Q Φ e)
    (hk : HasDimension (fun {X Y : D} (f : X ⟶ Y) => P f ∨ Q f) Φ k) :
    k ≤ min d e :=
  hk.le_of_holdsAbove (holdsAbove_or_min P Q Φ d e hP hQ)

/-- **Bounds for universally quantified properties.** Let \(P_k\) be morphism
properties indexed by any type \(K\), and \(\Phi_n:C\to\operatorname{Arr}(D)\)
arrow diagrams. A uniform bound for \(\forall k,P_k\) at \(d\) is exactly
a uniform bound for every \(P_k\) at the same degree. The type \(K\) may be empty.

Source: derived here. -/
theorem holdsAbove_forall_iff (P : K → MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HoldsAbove (fun {X Y : D} (f : X ⟶ Y) => ∀ k : K, P k f) Φ d ↔
      ∀ k : K, HoldsAbove (P k) Φ d := by
  constructor
  · intro h k n hn X
    exact h n hn X k
  · intro h n hn X k
    exact h k n hn X

/-- **An exact degree for universally quantified properties.** For properties
\(P_k\) indexed by any type \(K\) and arrow diagrams \(\Phi_n\), the universal
property has exact failure degree \(d\) exactly when all constituent bounds
hold there and some \(P_k\) has an actual last failure there. An empty type
\(K\) gives no exact failure degree.

Source: derived here. -/
theorem hasDimension_forall_iff (P : K → MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HasDimension (fun {X Y : D} (f : X ⟶ Y) => ∀ k : K, P k f) Φ d ↔
      (∀ k : K, HoldsAbove (P k) Φ d) ∧ ∃ k : K, HasDimension (P k) Φ d := by
  change (HoldsAbove (fun {X Y : D} (f : X ⟶ Y) => ∀ k : K, P k f) Φ d ∧
      d ∈ arrowFailureSupport (fun {X Y : D} (f : X ⟶ Y) => ∀ k : K, P k f) Φ) ↔ _
  rw [holdsAbove_forall_iff, arrowFailureSupport_forall]
  constructor
  · rintro ⟨h, hmem⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
    exact ⟨h, ⟨k, ⟨h k, hk⟩⟩⟩
  · rintro ⟨h, ⟨k, hk⟩⟩
    exact ⟨h, Set.mem_iUnion.mpr ⟨k, hk.2⟩⟩

/-- **One constituent bound suffices for an existential property.** For
properties \(P_k\) on morphisms of \(D\) and arrow diagrams \(\Phi_n\),
a bound for a chosen \(P_k\) at \(d\) gives a bound for \(\exists k,P_k\)
at \(d\). The chosen index supplies its actual existential witness.

Source: derived here. -/
theorem holdsAbove_exists_of_constituent (P : K → MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (k : K) (d : ℕ)
    (h : HoldsAbove (P k) Φ d) :
    HoldsAbove (fun {X Y : D} (f : X ⟶ Y) => ∃ k : K, P k f) Φ d := by
  intro n hn X
  exact ⟨k, h n hn X⟩

/-- **An exact existential degree lies below a constituent bound.** For
properties \(P_k\) and arrow diagrams, a bound at \(d\) for any chosen \(P_k\)
bounds every exact failure degree \(e\) of \(\exists k,P_k\). No nonempty-index
assumption is hidden: the chosen \(k\) is part of the data.

Source: derived here. -/
theorem hasDimension_exists_le_of_constituent_bound (P : K → MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (k : K) (d e : ℕ)
    (h : HoldsAbove (P k) Φ d)
    (he : HasDimension (fun {X Y : D} (f : X ⟶ Y) => ∃ k : K, P k f) Φ e) :
    e ≤ d :=
  he.le_of_holdsAbove (holdsAbove_exists_of_constituent P Φ k d h)

/-- **A property implication transports uniform bounds.** Let \(P,Q\) be
morphism properties on \(D\) with \(P(f)\Rightarrow Q(f)\) for every morphism.
For any arrow-diagram family, a uniform bound for \(P\) at \(d\) gives the
same bound for \(Q\).

Source: derived here. -/
theorem holdsAbove_of_property_imp (P Q : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ)
    (hPQ : ∀ {X Y : D} (f : X ⟶ Y), P f → Q f)
    (h : HoldsAbove P Φ d) : HoldsAbove Q Φ d := by
  intro n hn X
  exact hPQ ((Φ n).obj X).hom (h n hn X)

/-- **Failure degree decreases when the property weakens.** Let \(P,Q\) be
morphism properties with \(P(f)\Rightarrow Q(f)\). For arrow diagrams with
a uniform \(P\)-bound at \(d\), any exact \(Q\)-failure degree \(e\) satisfies
\(e\le d\). A boundary failure for \(P\) is not required.

Source: derived here. -/
theorem hasDimension_le_of_property_imp (P Q : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d e : ℕ)
    (hPQ : ∀ {X Y : D} (f : X ⟶ Y), P f → Q f)
    (hP : HoldsAbove P Φ d) (hQ : HasDimension Q Φ e) : e ≤ d :=
  hQ.le_of_holdsAbove (holdsAbove_of_property_imp P Q Φ d hPQ hP)

end CategoryTheory.FunctorFamily.ArrowFailure
