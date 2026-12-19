/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureSupport

/-!
# Uniform bounds and exact failure degrees for arrow diagrams

Let \(\Phi_n:C\to\operatorname{Arr}(D)\) be a family indexed by natural numbers,
and let \(P\) be a morphism property on \(D\). A uniform bound at \(d\) means
that every morphism of every diagram with \(n>d\) has \(P\). An exact failure
degree requires this bound and an actual failure witness at \(d\).

Thus exact failure degrees are greatest elements of the failure support. They
are unique. A bounded family has an exact failure degree exactly when its failure
support is nonempty; empty supports satisfy every bound and have no exact degree.
The source and target categories need no zero objects or additive structure.

Source: derived here.
-/

@[expose] public noncomputable section

universe uC vC uD vD

namespace CategoryTheory.FunctorFamily.ArrowFailure

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

/-- **A uniform bound on failures.** Let \(C,D\) be categories,
\(\Phi_n:C\to\operatorname{Arr}(D)\) arrow diagrams, and \(P\) a morphism
property on \(D\). This asserts \(P(\Phi_n(X))\) for every \(n>d\) and \(X\in C\).

Source: derived here. -/
def HoldsAbove (P : MorphismProperty D) (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) : Prop :=
  ∀ n : ℕ, d < n → ∀ X : C, P ((Φ n).obj X).hom

/-- **An exact failure degree.** For categories \(C,D\), arrow diagrams
\(\Phi_n:C\to\operatorname{Arr}(D)\), and a morphism property \(P\), this is
a uniform bound at \(d\) together with some \(X\in C\) where \(\Phi_d(X)\)
fails \(P\). The failure witness is required even at degree zero.

Source: derived here. -/
def HasDimension (P : MorphismProperty D) (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) : Prop :=
  HoldsAbove P Φ d ∧ d ∈ arrowFailureSupport P Φ

/-- **Increasing a uniform bound.** For a morphism property \(P\) and arrow
diagrams \(\Phi_n:C\to\operatorname{Arr}(D)\), a bound at \(d\) implies a bound
at every \(e\ge d\). No invariance hypothesis on \(P\) is required.

Source: derived here. -/
theorem HoldsAbove.mono {P : MorphismProperty D} {Φ : ℕ → (C ⥤ Arrow D)}
    {d e : ℕ} (h : HoldsAbove P Φ d) (hde : d ≤ e) : HoldsAbove P Φ e := by
  intro n hn X
  exact h n (lt_of_le_of_lt hde hn) X

/-- **Bounds are upper bounds for the failure support.** Let \(C,D\) be
categories, \(P\) a morphism property on \(D\), and \(\Phi_n\) arrow diagrams.
All maps beyond \(d\) have \(P\) exactly when every failure index is at most \(d\).

Source: derived here. -/
theorem holdsAbove_iff_forall_le (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HoldsAbove P Φ d ↔ ∀ n : ℕ, n ∈ arrowFailureSupport P Φ → n ≤ d := by
  classical
  constructor
  · intro h n hn
    by_contra hnd
    obtain ⟨X, hX⟩ := hn
    exact hX (h n (Nat.lt_of_not_ge hnd) X)
  · intro h n hn X
    by_contra hX
    exact (not_le_of_gt hn) (h n ⟨X, hX⟩)

/-- **An empty support gives every bound.** For any categories \(C,D\),
property \(P\), and arrow-diagram family \(\Phi_n\), empty failure support
implies a uniform bound at every natural degree. Empty source categories are allowed.

Source: derived here. -/
theorem holdsAbove_of_support_eq_empty (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (h : arrowFailureSupport P Φ = ∅) (d : ℕ) :
    HoldsAbove P Φ d := by
  intro n _ X
  exact (arrowFailureSupport_eq_empty_iff P Φ).mp h n X

/-- **An empty support has no exact failure degree.** For any arrow-diagram
family and morphism property, an empty failure support has no boundary witness.
Consequently it has no exact failure degree, although every uniform bound holds.

Source: derived here. -/
theorem not_hasDimension_of_support_eq_empty (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (h : arrowFailureSupport P Φ = ∅) (d : ℕ) :
    ¬ HasDimension P Φ d := by
  rintro ⟨_, hmem⟩
  rw [h] at hmem
  exact hmem

/-- **An exact failure degree is below every uniform bound.** Let
\(\Phi_n:C\to\operatorname{Arr}(D)\) be arrow diagrams and \(P\) a morphism
property. An actual last failure at \(d\), together with a uniform bound at \(e\),
implies \(d\le e\).

Source: derived here. -/
theorem HasDimension.le_of_holdsAbove {P : MorphismProperty D}
    {Φ : ℕ → (C ⥤ Arrow D)} {d e : ℕ}
    (hd : HasDimension P Φ d) (he : HoldsAbove P Φ e) : d ≤ e :=
  (holdsAbove_iff_forall_le P Φ e).mp he d hd.2

/-- **Uniqueness of an exact failure degree.** For a fixed morphism property
and family of arrow diagrams, two exact failure degrees are equal. Each boundary
witness lies below the other degree's uniform bound.

Source: derived here. -/
theorem HasDimension.unique {P : MorphismProperty D} {Φ : ℕ → (C ⥤ Arrow D)}
    {d e : ℕ} (hd : HasDimension P Φ d) (he : HasDimension P Φ e) : d = e :=
  Nat.le_antisymm (hd.le_of_holdsAbove he.1) (he.le_of_holdsAbove hd.1)

/-- **The greatest failure index.** For categories \(C,D\), property \(P\),
and diagrams \(\Phi_n:C\to\operatorname{Arr}(D)\), exact failure degree \(d\)
means that \(d\) belongs to the failure support and bounds all its other indices.
This separates the upper bound from the required actual witness.

Source: derived here. -/
theorem hasDimension_iff_greatest_failure (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d : ℕ) :
    HasDimension P Φ d ↔
      d ∈ arrowFailureSupport P Φ ∧
        ∀ n : ℕ, n ∈ arrowFailureSupport P Φ → n ≤ d := by
  rw [HasDimension, holdsAbove_iff_forall_le]
  constructor
  · rintro ⟨h, hmem⟩
    exact ⟨hmem, h⟩
  · rintro ⟨hmem, h⟩
    exact ⟨h, hmem⟩

/-- **Removing a boundary without a failure.** For a morphism property \(P\)
and arrow diagrams \(\Phi_n\), assume a bound at \(d+1\) and no failure there.
Then the uniform bound improves to \(d\). Both hypotheses concern the same maps.

Source: derived here. -/
theorem HoldsAbove.pred_of_not_mem {P : MorphismProperty D}
    {Φ : ℕ → (C ⥤ Arrow D)} {d : ℕ}
    (h : HoldsAbove P Φ (d + 1)) (hmem : d + 1 ∉ arrowFailureSupport P Φ) :
    HoldsAbove P Φ d := by
  classical
  apply (holdsAbove_iff_forall_le P Φ d).mpr
  intro n hn
  by_contra hnd
  have hlower : d + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnd)
  have hupper : n ≤ d + 1 := (holdsAbove_iff_forall_le P Φ (d + 1)).mp h n hn
  have heq : n = d + 1 := Nat.le_antisymm hupper hlower
  apply hmem
  simpa only [heq] using hn

/-- **A bound either has a boundary witness or improves.** For a family of
arrow diagrams with a uniform property bound at \(d+1\), either that degree
is an exact failure degree or the bound can be lowered to \(d\).
The result does not require the source category to be nonempty.

Source: derived here. -/
theorem HoldsAbove.hasDimension_or_pred {P : MorphismProperty D}
    {Φ : ℕ → (C ⥤ Arrow D)} {d : ℕ} (h : HoldsAbove P Φ (d + 1)) :
    HasDimension P Φ (d + 1) ∨ HoldsAbove P Φ d := by
  classical
  by_cases hmem : d + 1 ∈ arrowFailureSupport P Φ
  · exact Or.inl ⟨h, hmem⟩
  · exact Or.inr (h.pred_of_not_mem hmem)

/-- **Existence of a last failure.** Let \(C,D\) be categories,
\(\Phi_n:C\to\operatorname{Arr}(D)\) arrow diagrams, and \(P\) a morphism
property. An exact failure degree exists exactly when some uniform bound exists
and the failure support is nonempty. Boundedness alone does not supply a witness.

Source: derived here. -/
theorem exists_hasDimension_iff (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) :
    (∃ d : ℕ, HasDimension P Φ d) ↔
      (∃ d : ℕ, HoldsAbove P Φ d) ∧ (arrowFailureSupport P Φ).Nonempty := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨⟨d, hd.1⟩, ⟨d, hd.2⟩⟩
  · rintro ⟨⟨d, hd⟩, hnonempty⟩
    have h : ∀ e : ℕ, HoldsAbove P Φ e → ∃ n : ℕ, HasDimension P Φ n := by
      intro e
      induction e with
      | zero =>
        intro hzero
        obtain ⟨n, hn⟩ := hnonempty
        have hnle : n ≤ 0 := (holdsAbove_iff_forall_le P Φ 0).mp hzero n hn
        have hneq : n = 0 := Nat.le_antisymm hnle (Nat.zero_le n)
        refine ⟨0, hzero, ?_⟩
        simpa only [hneq] using hn
      | succ e ih =>
        intro he
        rcases he.hasDimension_or_pred with hdim | hpred
        · exact ⟨e + 1, hdim⟩
        · exact ih hpred
    exact h d hd

/-- **Bounds for a singleton failure support.** For arrow diagrams and a
morphism property with failure support \(\{d\}\), the uniform bound at \(e\)
holds exactly when \(d\le e\). The singleton includes a genuine failure witness.

Source: derived here. -/
theorem holdsAbove_iff_of_support_eq_singleton (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d e : ℕ) (h : arrowFailureSupport P Φ = {d}) :
    HoldsAbove P Φ e ↔ d ≤ e := by
  rw [holdsAbove_iff_forall_le]
  constructor
  · intro hb
    apply hb d
    rw [h]
    rfl
  · intro hde n hn
    rw [h] at hn
    change n = d at hn
    rw [hn]
    exact hde

/-- **An exact degree for a singleton support.** Let \(C,D\) be categories,
\(P\) a morphism property, and \(\Phi_n\) arrow diagrams with failure support
\(\{d\}\). Their exact failure degree is \(d\), and no other degree is exact.

Source: derived here. -/
theorem hasDimension_iff_of_support_eq_singleton (P : MorphismProperty D)
    (Φ : ℕ → (C ⥤ Arrow D)) (d e : ℕ) (h : arrowFailureSupport P Φ = {d}) :
    HasDimension P Φ e ↔ e = d := by
  have hd : HasDimension P Φ d := by
    refine ⟨(holdsAbove_iff_of_support_eq_singleton P Φ d d h).mpr le_rfl, ?_⟩
    rw [h]
    rfl
  constructor
  · intro he
    exact he.unique hd
  · rintro rfl
    exact hd

/-- **Uniform bounds transport through complete diagram isomorphisms.**
Let \(P\) be invariant under arrow isomorphisms in \(D\), and let
\(\Phi_n,\Psi_n:C\to\operatorname{Arr}(D)\) be naturally isomorphic at every
index. Their uniform property bounds agree at every degree.

Source: derived here. -/
theorem holdsAbove_natIso_iff (P : MorphismProperty D) [P.RespectsIso]
    (Φ Ψ : ℕ → (C ⥤ Arrow D)) (e : ∀ n : ℕ, Φ n ≅ Ψ n) (d : ℕ) :
    HoldsAbove P Φ d ↔ HoldsAbove P Ψ d := by
  rw [holdsAbove_iff_forall_le, holdsAbove_iff_forall_le,
    arrowFailureSupport_congr_natIso P Φ Ψ e]

/-- **Exact degrees transport through complete diagram isomorphisms.**
For an arrow-isomorphism-invariant property \(P\) and naturally isomorphic
families \(\Phi_n,\Psi_n:C\to\operatorname{Arr}(D)\), exact failure degrees
agree, including the boundary witnesses and the uniform upper bounds.

Source: derived here. -/
theorem hasDimension_natIso_iff (P : MorphismProperty D) [P.RespectsIso]
    (Φ Ψ : ℕ → (C ⥤ Arrow D)) (e : ∀ n : ℕ, Φ n ≅ Ψ n) (d : ℕ) :
    HasDimension P Φ d ↔ HasDimension P Ψ d := by
  change (HoldsAbove P Φ d ∧ d ∈ arrowFailureSupport P Φ) ↔
    (HoldsAbove P Ψ d ∧ d ∈ arrowFailureSupport P Ψ)
  rw [holdsAbove_natIso_iff P Φ Ψ e d, arrowFailureSupport_congr_natIso P Φ Ψ e]

end CategoryTheory.FunctorFamily.ArrowFailure
