/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureFiniteRepresentatives
public import MathlibExtTest.Algebra.Category.ModuleCat.ZeroDivisorMatrixFailureDegrees

/-!
# Pointwise eventual monomorphisms without a uniform bound

Let \(R=\mathbb Z/6\) and let \(p:R^2\to R\), \(p(y,z)=2y+3z\), be the
actual nonzero projection from the split zero-divisor matrix pair. It is epic
and is not monic. On the discrete category of natural numbers, the diagram at
degree \(n\) has \(p\) at object \(n\) and \(1_R\) at every other object.

Each object \(m\) is therefore monic at every degree \(n>m\), but every degree
has an actual nonmonic witness. The global Mono failure support is all \(\mathbb N\)
and has no uniform bound or exact finite failure degree. Source reindexing to
the single object zero has support \(\{0\}\), a uniform bound at zero and exact
failure degree zero. Its source functor does not cover the original objects
up to isomorphism. No finite list of original objects gives such a cover.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.FunctorFamily

namespace MathlibExtTest.ArrowFailurePointwiseUniformCounterexample

open MathlibExtTest.ZeroDivisorMatrixFailureDegrees

/-- **The diagonal family of projection failures.** Let \(R=\mathbb Z/6\) and
\(p:R^2\to R\), \(p(y,z)=2y+3z\), be the nonmonic projection. At degree
\(n\), the discrete natural-number diagram has \(p\) at object \(n\) and
\(1_R\) at all other objects. All source morphisms are identities.

Source: derived here. -/
def projectionDiagrams (n : ℕ) : Discrete ℕ ⥤ Arrow (ModuleCat.{0} R) :=
  Discrete.functor (fun m : ℕ =>
    if m = n then Arrow.mk projection else Arrow.mk (𝟙 M))

/-- **Every object is eventually monic.** In the diagonal projection family
over \(\mathbb Z/6\), object \(m\) has an identity arrow at every degree
\(n>m\). Its individual eventual Mono bound is the explicit number \(m\).

Source: derived here. -/
theorem pointwise_eventually_mono (X : Discrete ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, d < n → Mono ((projectionDiagrams n).obj X).hom := by
  refine ⟨X.as, ?_⟩
  intro n hn
  have hne : X.as ≠ n := ne_of_lt hn
  change Mono ((if X.as = n then Arrow.mk projection else Arrow.mk (𝟙 M)).hom)
  rw [if_neg hne]
  infer_instance

/-- **Every degree has an actual nonmonic witness.** For the diagonal family
over \(\mathbb Z/6\), object \(n\) carries the nonmonic projection at degree
\(n\). The global Mono failure support is therefore all natural numbers.

Source: derived here. -/
theorem support_mono_univ :
    arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
      projectionDiagrams = Set.univ := by
  apply Set.ext
  intro n
  constructor
  · intro _
    trivial
  · intro _
    refine ⟨(⟨n⟩ : Discrete ℕ), ?_⟩
    change ¬ Mono ((if n = n then Arrow.mk projection else Arrow.mk (𝟙 M)).hom)
    rw [if_pos rfl]
    exact projection_not_mono

/-- **No uniform Mono bound exists.** For any proposed bound \(d\) on the
diagonal projection family over \(\mathbb Z/6\), degree \(d+1\) has the
actual nonmonic projection at source object \(d+1\). Thus the pointwise
eventual Mono statements do not give a uniform bound.

Source: derived here. -/
theorem not_holdsAbove_mono (d : ℕ) :
    ¬ ArrowFailure.HoldsAbove
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f) projectionDiagrams d := by
  intro h
  have hmem : d + 1 ∈ arrowFailureSupport
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f) projectionDiagrams := by
    rw [support_mono_univ]
    trivial
  have hle : d + 1 ≤ d :=
    (ArrowFailure.holdsAbove_iff_forall_le _ projectionDiagrams d).mp h (d + 1) hmem
  exact (not_le_of_gt (Nat.lt_succ_self d)) hle

/-- **There is no exact finite Mono failure degree.** The diagonal projection
family over \(\mathbb Z/6\) has a failure at every degree and no uniform
upper bound. It therefore has no exact Mono failure degree at any \(d\).

Source: derived here. -/
theorem not_hasDimension_mono (d : ℕ) :
    ¬ ArrowFailure.HasDimension
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f) projectionDiagrams d := by
  intro h
  exact not_holdsAbove_mono d h.1

/-- **The source selector for object zero.** The functor from the one-object
discrete category to the discrete natural-number category selects the object
zero. It sees the degree-zero projection and all subsequent identity arrows.

Source: derived here. -/
def selectZero : Discrete PUnit ⥤ Discrete ℕ :=
  Discrete.functor (fun _ : PUnit => (⟨0⟩ : Discrete ℕ))

/-- **Source selection reduces the support to zero.** For the diagonal
projection family over \(\mathbb Z/6\), source reindexing to object zero
has Mono failure support \(\{0\}\). All higher reindexed arrows are identities.

Source: derived here. -/
theorem support_mono_selectZero :
    arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
      (fun n => selectZero ⋙ projectionDiagrams n) = {0} := by
  apply Set.ext
  intro n
  cases n with
  | zero =>
    constructor
    · intro _
      rfl
    · intro _
      refine ⟨(⟨PUnit.unit⟩ : Discrete PUnit), ?_⟩
      change ¬ Mono projection
      exact projection_not_mono
  | succ n =>
    constructor
    · rintro ⟨X, hX⟩
      change ¬ Mono (𝟙 M) at hX
      exact False.elim (hX inferInstance)
    · intro hzero
      exact False.elim (Nat.succ_ne_zero n hzero)

/-- **The selected source has a uniform bound at zero.** The one-object
restriction of the diagonal projection family over \(\mathbb Z/6\) has
only its actual degree-zero failure. Every positive reindexed map is monic.

Source: derived here. -/
theorem selectZero_holdsAbove_zero :
    ArrowFailure.HoldsAbove
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
      (fun n => selectZero ⋙ projectionDiagrams n) 0 :=
  (ArrowFailure.holdsAbove_iff_of_support_eq_singleton _
    (fun n => selectZero ⋙ projectionDiagrams n) 0 0 support_mono_selectZero).mpr le_rfl

/-- **The selected source has exact failure degree zero.** For the one-object
restriction of the diagonal projection family over \(\mathbb Z/6\), exact
Mono failure degree \(d\) exists precisely when \(d=0\). The selected source
retains its actual projection witness at degree zero.

Source: derived here. -/
theorem selectZero_hasDimension_iff (d : ℕ) :
    ArrowFailure.HasDimension
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
      (fun n => selectZero ⋙ projectionDiagrams n) d ↔ d = 0 :=
  ArrowFailure.hasDimension_iff_of_support_eq_singleton _
    (fun n => selectZero ⋙ projectionDiagrams n) 0 d support_mono_selectZero

/-- **Source selection strictly loses original failure witnesses.** The
diagonal projection family over \(\mathbb Z/6\) has global Mono support
\(\mathbb N\), whereas its restriction to source object zero has support
\(\{0\}\). The actual degree-one projection witness is omitted by that source.

Source: derived here. -/
theorem source_reindex_loses_failure :
    arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
      (fun n => selectZero ⋙ projectionDiagrams n) ≠
      arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
        projectionDiagrams := by
  rw [support_mono_selectZero, support_mono_univ]
  intro h
  have hone : (1 : ℕ) ∈ (Set.univ : Set ℕ) := by trivial
  rw [← h] at hone
  change (1 : ℕ) = 0 at hone
  exact (by decide : (1 : ℕ) ≠ 0) hone

/-- **The selected source does not cover all objects up to isomorphism.**
The source functor selecting zero in the diagonal projection example cannot
represent every discrete natural-number object. Otherwise the actual
arrow-isomorphism-invariant Mono property would reflect all original failures,
contradicting the strict support loss.

Source: derived here. -/
theorem selectZero_not_objIsoCover :
    ¬ (∀ X : Discrete ℕ, ∃ Y : Discrete PUnit, Nonempty (selectZero.obj Y ≅ X)) := by
  intro hcover
  apply source_reindex_loses_failure
  exact arrowFailureSupport_precomposition_eq_of_objIsoCover
    (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
    projectionDiagrams selectZero hcover

/-- **No finite object-isomorphism representative list exists.** In the
diagonal projection family over \(\mathbb Z/6\), every source object is
eventually monic, but no uniform bound exists. A finite list covering every
source object up to isomorphism would yield the explicit finite-max bound,
so no such representative list can cover the discrete natural-number category.

Source: derived here. -/
theorem no_finite_objIso_representatives :
    ¬ (∃ xs : List (Discrete ℕ), ∀ X : Discrete ℕ,
      ∃ Y : Discrete ℕ, Y ∈ xs ∧ Nonempty (Y ≅ X)) := by
  rintro ⟨xs, hcover⟩
  obtain ⟨d, hd⟩ := ArrowFailure.exists_holdsAbove_of_pointwise_eventual
    (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
    projectionDiagrams xs hcover pointwise_eventually_mono
  exact not_holdsAbove_mono d hd

end MathlibExtTest.ArrowFailurePointwiseUniformCounterexample
