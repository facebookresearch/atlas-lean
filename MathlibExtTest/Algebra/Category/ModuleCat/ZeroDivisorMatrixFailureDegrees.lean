/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureDegreeProperties

/-!
# Distinct failure witnesses for matrices over a ring with zero divisors

Let \(R=\mathbb Z/6\), \(M=R\), and \(N=R^2\). The nonzero zero divisors
\(2,3\) give matrices \(i(x)=(2x,3x)\) and \(p(y,z)=2y+3z\). Since
\(2^2+3^2=1\) in \(R\), their composite \(p i\) is the identity. Thus \(i\)
is monic and \(p\) is epic. The nonzero vector \((3,0)\) is killed by \(i p\),
so \(i p\ne1\), \(i\) is not epic, and \(p\) is not monic.

At degree zero, an arrow diagram on a two-object discrete category has these
two arrows. At every positive degree both objects have the identity of \(M\).
The Mono and Epi failure supports are each \(\{0\}\), while Mono-or-Epi has
empty failure support. Separate failure witnesses therefore do not give a
common disjunction witness, even for nonzero maps and a bounded family.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.FunctorFamily

namespace MathlibExtTest.ZeroDivisorMatrixFailureDegrees

/-- **The coefficient ring.** The ring \(R=\mathbb Z/6\) has the nonzero
zero divisors \(2\) and \(3\), which will be the entries of both matrices.

Source: derived here. -/
abbrev R := ZMod 6

/-- **The rank-one module.** Let \(R=\mathbb Z/6\). The source module \(M\)
is the regular \(R\)-module with its native module-category structure.

Source: derived here. -/
abbrev M : ModuleCat.{0} R := ModuleCat.of R R

/-- **The rank-two module.** Let \(R=\mathbb Z/6\). The module \(N\) is
\(R^2\), with the coordinatewise \(R\)-action.

Source: derived here. -/
abbrev N : ModuleCat.{0} R := ModuleCat.of R (R × R)

/-- **Nonzero zero-divisor entries.** In \(R=\mathbb Z/6\), both matrix entries
\(2,3\) are nonzero, and their product is zero.

Source: derived here. -/
theorem matrix_entries_nonzero_product_zero :
    (2 : R) ≠ 0 ∧ (3 : R) ≠ 0 ∧ (2 : R) * (3 : R) = 0 := by
  decide

/-- **The column matrix.** For \(R=\mathbb Z/6\), define
\(i:R\to R^2\) by \(i(x)=(2x,3x)\). This is an actual \(R\)-linear map.

Source: derived here. -/
def inclusion : M ⟶ N := ModuleCat.ofHom
  { toFun := fun x => ((2 : R) * x, (3 : R) * x)
    map_add' := by
      intro x y
      apply Prod.ext
      · change (2 : R) * (x + y) = (2 : R) * x + (2 : R) * y
        exact mul_add _ _ _
      · change (3 : R) * (x + y) = (3 : R) * x + (3 : R) * y
        exact mul_add _ _ _
    map_smul' := by
      intro r x
      apply Prod.ext
      · change (2 : R) * (r * x) = r * ((2 : R) * x)
        rw [← mul_assoc, mul_comm (2 : R) r, mul_assoc]
      · change (3 : R) * (r * x) = r * ((3 : R) * x)
        rw [← mul_assoc, mul_comm (3 : R) r, mul_assoc] }

/-- **The row matrix.** For \(R=\mathbb Z/6\), define
\(p:R^2\to R\) by \(p(y,z)=2y+3z\). This is an actual \(R\)-linear map.

Source: derived here. -/
def projection : N ⟶ M := ModuleCat.ofHom
  { toFun := fun x => (2 : R) * x.1 + (3 : R) * x.2
    map_add' := by
      intro x y
      change (2 : R) * (x.1 + y.1) + (3 : R) * (x.2 + y.2) =
        ((2 : R) * x.1 + (3 : R) * x.2) + ((2 : R) * y.1 + (3 : R) * y.2)
      simp only [mul_add, add_assoc, add_left_comm, add_comm]
    map_smul' := by
      intro r x
      change (2 : R) * (r * x.1) + (3 : R) * (r * x.2) =
        r * ((2 : R) * x.1 + (3 : R) * x.2)
      simp only [mul_add, mul_assoc, mul_comm, mul_left_comm] }

/-- **The split identity.** For the matrices \(i(x)=(2x,3x)\) and
\(p(y,z)=2y+3z\) over \(\mathbb Z/6\), the composite \(p i\) is the identity
of the rank-one module, because \(2^2+3^2=1\) in the coefficient ring.

Source: derived here. -/
theorem inclusion_comp_projection : inclusion ≫ projection = 𝟙 M := by
  ext x
  change (2 : R) * ((2 : R) * x) + (3 : R) * ((3 : R) * x) = x
  rw [← mul_assoc, ← mul_assoc, ← add_mul,
    show (2 : R) * (2 : R) + (3 : R) * (3 : R) = 1 by decide, one_mul]

/-- **The other composite is not the identity.** Over \(R=\mathbb Z/6\),
\(i p\ne1_{R^2}\), since \(i p\) kills the nonzero vector \((3,0)\).
This is an explicit obstruction to invertibility of either matrix.

Source: derived here. -/
theorem projection_comp_inclusion_ne_id : projection ≫ inclusion ≠ 𝟙 N := by
  intro h
  have hval := congrArg (fun f : N ⟶ N => f.hom ((3 : R), (0 : R))) h
  have hfst := congrArg Prod.fst hval
  change (2 : R) * ((2 : R) * (3 : R) + (3 : R) * 0) = (3 : R) at hfst
  rw [show (2 : R) * ((2 : R) * (3 : R) + (3 : R) * 0) = 0 by decide] at hfst
  exact (by decide : (0 : R) ≠ 3) hfst

/-- **The column is monic.** The matrix \(i:R\to R^2\), with
\(R=\mathbb Z/6\) and entries \((2,3)\), is monic because the row \(p\)
is a left inverse. Neither entry is assumed to be a unit.

Source: derived here. -/
theorem inclusion_mono : Mono inclusion := by
  constructor
  intro Z f g hfg
  have h := congrArg (fun k => k ≫ projection) hfg
  simpa only [Category.assoc, inclusion_comp_projection, Category.comp_id] using h

/-- **The row is epic.** The matrix \(p:R^2\to R\), with
\(R=\mathbb Z/6\) and entries \((2,3)\), is epic because the column \(i\)
is a right inverse.

Source: derived here. -/
theorem projection_epi : Epi projection := by
  constructor
  intro Z f g hfg
  have h := congrArg (fun k => inclusion ≫ k) hfg
  simpa only [← Category.assoc, inclusion_comp_projection, Category.id_comp] using h

/-- **The column is not epic.** For the matrices over \(\mathbb Z/6\), if
\(i\) were epic, cancellation in \(i p i=i\) would give \(i p=1\), contrary
to the explicit nonzero vector witness \((3,0)\).

Source: derived here. -/
theorem inclusion_not_epi : ¬ Epi inclusion := by
  intro h
  letI := h
  apply projection_comp_inclusion_ne_id
  apply (cancel_epi inclusion).mp
  rw [← Category.assoc, inclusion_comp_projection, Category.id_comp, Category.comp_id]

/-- **The row is not monic.** For the matrices over \(\mathbb Z/6\), if
\(p\) were monic, cancellation in \(p i p=p\) would give \(i p=1\), contrary
to the explicit nonzero vector witness \((3,0)\).

Source: derived here. -/
theorem projection_not_mono : ¬ Mono projection := by
  intro h
  letI := h
  apply projection_comp_inclusion_ne_id
  apply (cancel_mono projection).mp
  rw [Category.assoc, inclusion_comp_projection, Category.comp_id, Category.id_comp]

/-- **Both matrices are nonzero.** For \(R=\mathbb Z/6\), the first coordinate
of \(i(1)\) and the value \(p(1,0)\) are both \(2\). Since \(2\ne0\) in
\(R\), both matrix maps are nonzero.

Source: derived here. -/
theorem matrix_maps_ne_zero : inclusion ≠ 0 ∧ projection ≠ 0 := by
  constructor
  · intro h
    have hval := congrArg (fun f : M ⟶ N => f.hom (1 : R)) h
    have hfst := congrArg Prod.fst hval
    change (2 : R) * 1 = 0 at hfst
    rw [mul_one] at hfst
    exact (by decide : (2 : R) ≠ 0) hfst
  · intro h
    have hval := congrArg (fun f : N ⟶ M => f.hom ((1 : R), (0 : R))) h
    change (2 : R) * 1 + (3 : R) * 0 = 0 at hval
    rw [mul_one, mul_zero, add_zero] at hval
    exact (by decide : (2 : R) ≠ 0) hval

private theorem inclusion_not_isIso : ¬ IsIso inclusion := by
  intro h
  letI := h
  exact inclusion_not_epi inferInstance

private theorem projection_not_isIso : ¬ IsIso projection := by
  intro h
  letI := h
  exact projection_not_mono inferInstance

/-- **The degree-zero matrix diagram.** In the two-object discrete category,
one object is sent to \(i:R\to R^2\) and the other to \(p:R^2\to R\),
where \(R=\mathbb Z/6\). All source morphisms are identities.

Source: derived here. -/
def atZero : Discrete Bool ⥤ Arrow (ModuleCat.{0} R) :=
  Discrete.functor (fun b : Bool => if b then Arrow.mk projection else Arrow.mk inclusion)

/-- **A bounded family retaining the actual matrix arrows.** Let
\(R=\mathbb Z/6\), \(i(x)=(2x,3x)\), and \(p(y,z)=2y+3z\). At degree zero
the two-object discrete diagram has \(i,p\); at every positive degree it has
\(1_R\) at both objects. Each diagram includes its identity commutative squares.

Source: derived here. -/
def diagrams (n : ℕ) : Discrete Bool ⥤ Arrow (ModuleCat.{0} R) :=
  if n = 0 then atZero else Discrete.functor (fun _ : Bool => Arrow.mk (𝟙 M))

/-- **The Mono failure support is exactly degree zero.** For the matrix family
with \(i,p\) at degree zero and identities at positive degrees, the projection
object witnesses the failure of Mono at zero. Every positive map is monic.

Source: derived here. -/
theorem support_mono :
    arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f)
      diagrams = {0} := by
  apply Set.ext
  intro n
  cases n with
  | zero =>
    constructor
    · intro _
      rfl
    · intro _
      refine ⟨(⟨true⟩ : Discrete Bool), ?_⟩
      change ¬ Mono projection
      exact projection_not_mono
  | succ n =>
    constructor
    · rintro ⟨X, hX⟩
      change ¬ Mono (𝟙 M) at hX
      exact False.elim (hX inferInstance)
    · intro hzero
      exact False.elim (Nat.succ_ne_zero n hzero)

/-- **The Epi failure support is exactly degree zero.** For the matrices over
\(\mathbb Z/6\), the inclusion object witnesses the failure of Epi at zero.
Every positive map in the bounded two-object family is an identity.

Source: derived here. -/
theorem support_epi :
    arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Epi f)
      diagrams = {0} := by
  apply Set.ext
  intro n
  cases n with
  | zero =>
    constructor
    · intro _
      rfl
    · intro _
      refine ⟨(⟨false⟩ : Discrete Bool), ?_⟩
      change ¬ Epi inclusion
      exact inclusion_not_epi
  | succ n =>
    constructor
    · rintro ⟨X, hX⟩
      change ¬ Epi (𝟙 M) at hX
      exact False.elim (hX inferInstance)
    · intro hzero
      exact False.elim (Nat.succ_ne_zero n hzero)

/-- **The conjunction also fails exactly at zero.** For the bounded matrix
family over \(\mathbb Z/6\), Mono-and-Epi has failure support \(\{0\}\).
This is the union law applied to the actual two separate failure witnesses.

Source: derived here. -/
theorem support_mono_and_epi :
    arrowFailureSupport
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f ∧ Epi f) diagrams = {0} := by
  rw [arrowFailureSupport_and, support_mono, support_epi, Set.union_self]

/-- **The disjunction has no failures.** In the bounded two-object matrix
family over \(\mathbb Z/6\), the inclusion is monic and the projection is epic.
Thus every map has Mono-or-Epi, even though each separate property fails at zero.

Source: derived here. -/
theorem support_mono_or_epi :
    arrowFailureSupport
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f ∨ Epi f) diagrams = ∅ := by
  apply (arrowFailureSupport_eq_empty_iff _ diagrams).mpr
  intro n X
  cases n with
  | zero =>
    rcases X with ⟨b⟩
    cases b with
    | false => exact Or.inl inclusion_mono
    | true => exact Or.inr projection_epi
  | succ n => exact Or.inl inferInstance

/-- **A strict common-witness counterexample.** For the matrices \(i,p\) over
\(\mathbb Z/6\), the failure support of Mono-or-Epi is strictly smaller than
the intersection of the Mono and Epi failure supports: it is empty while the
intersection contains zero. The two failures occur at different source objects.

Source: derived here. -/
theorem support_or_ne_intersection :
    arrowFailureSupport
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f ∨ Epi f) diagrams ≠
      arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f) diagrams ∩
        arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Epi f) diagrams := by
  intro h
  have hzero : (0 : ℕ) ∈
      arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f) diagrams ∩
        arrowFailureSupport (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Epi f) diagrams := by
    rw [support_mono, support_epi]
    exact ⟨rfl, rfl⟩
  rw [← h, support_mono_or_epi] at hzero
  exact hzero

/-- **Exact failure degrees of the four property profiles.** For the bounded
matrix family over \(\mathbb Z/6\), Mono, Epi, and Mono-and-Epi each have exact
failure degree zero. Mono-or-Epi has no exact failure degree at any \(d\),
since its failure support is empty. All uniform bounds and witnesses are retained.

Source: derived here. -/
theorem exact_failure_degrees (d : ℕ) :
    (ArrowFailure.HasDimension
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f) diagrams d ↔ d = 0) ∧
    (ArrowFailure.HasDimension
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Epi f) diagrams d ↔ d = 0) ∧
    (ArrowFailure.HasDimension
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f ∧ Epi f) diagrams d ↔ d = 0) ∧
    ¬ ArrowFailure.HasDimension
      (fun {X Y : ModuleCat.{0} R} (f : X ⟶ Y) => Mono f ∨ Epi f) diagrams d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ArrowFailure.hasDimension_iff_of_support_eq_singleton _ diagrams 0 d support_mono
  · exact ArrowFailure.hasDimension_iff_of_support_eq_singleton _ diagrams 0 d support_epi
  · exact ArrowFailure.hasDimension_iff_of_support_eq_singleton _ diagrams 0 d
      support_mono_and_epi
  · exact ArrowFailure.not_hasDimension_of_support_eq_empty _ diagrams
      support_mono_or_epi d

end MathlibExtTest.ZeroDivisorMatrixFailureDegrees
