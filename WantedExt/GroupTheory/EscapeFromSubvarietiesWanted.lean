/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace MathlibExt.GroupTheory.EscapeFromSubvarietiesWanted

open scoped Pointwise LinearAlgebra.Projectivization

/-- Projective complexity bounds the ambient dimension, number of homogeneous equations,
and their degrees, as in Breuillard–Green–Tao, Section 3. -/
def HasProjectiveComplexity {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (S : Set (ℙ k (ι → k))) (M : ℕ) : Prop :=
  Fintype.card ι ≤ M + 1 ∧
    ∃ (r : ℕ) (P : Fin r → MvPolynomial ι k), r ≤ M ∧
      (∀ i, ∃ d ≤ M, (P i).IsHomogeneous d) ∧
      S = {x | ∀ i, MvPolynomial.eval x.rep (P i) = 0}

/-- Quasiprojective complexity: a difference of two projective varieties of complexity
at most the same bound, in the fixed ambient projective space. -/
def HasVarietyComplexity {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (S : Set (ℙ k (ι → k))) (M : ℕ) : Prop :=
  ∃ V W, HasProjectiveComplexity V M ∧ HasProjectiveComplexity W M ∧ S = V \ W

/-- A set `S` is Zariski closed in `T` if `S = T ∩ Z` for a projective zero locus `Z` of finitely
many homogeneous equations, with no prescribed complexity bound. -/
def IsZariskiClosedIn {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (S T : Set (ℙ k (ι → k))) : Prop :=
  ∃ (N : ℕ) (Z : Set (ℙ k (ι → k))), HasProjectiveComplexity Z N ∧ S = T ∩ Z

/-- The Segre map sends homogeneous coordinates `([xᵢ], [yⱼ])` to the point whose `(i,j)` coordinate
is `xᵢ yⱼ`. -/
noncomputable def segre {k : Type*} [Field k] {ι κ : Type*}
    (x : ℙ k (ι → k)) (y : ℙ k (κ → k)) : ℙ k (ι × κ → k) :=
  Projectivization.mk k (fun ij => x.rep ij.1 * y.rep ij.2) (by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp x.rep_ne_zero
    obtain ⟨j, hj⟩ := Function.ne_iff.mp y.rep_ne_zero
    intro h
    exact mul_ne_zero hi hj (congrFun h (i, j)))

/-- Bounded regular maps in the classical convention of Breuillard–Green–Tao, Section 3: source and
target have bounded complexity, and at most `M` quasiprojective pieces cover the source. The pieces
are relatively Zariski open, as Breuillard–Green–Tao's remark that the notion coincides with
classical regular maps requires; Definition 3.3 does not say so explicitly. On each piece the image
lies in one affine chart and its coordinates are ratios of homogeneous polynomials of matching
degrees at most `M`, with nonvanishing denominators. -/
def HasRegularMapComplexity {k : Type*} [Field k] {ι κ : Type*}
    [Fintype ι] [Fintype κ] {X Y : Type*}
    (eX : X → ℙ k (ι → k)) (eY : Y → ℙ k (κ → k)) (f : X → Y) (M : ℕ) : Prop :=
  HasVarietyComplexity (Set.range eX) M ∧
    HasVarietyComplexity (Set.range eY) M ∧
    ∃ (r : ℕ) (U : Fin r → Set X), r ≤ M ∧
      (∀ x, ∃ a, x ∈ U a) ∧
      ∀ a, IsZariskiClosedIn (Set.range eX \ eX '' U a) (Set.range eX) ∧
        HasVarietyComplexity (eX '' U a) M ∧
        ∃ (c : κ) (P Q : κ → MvPolynomial ι k),
          (∀ j, ∃ d ≤ M, (P j).IsHomogeneous d ∧ (Q j).IsHomogeneous d) ∧
          ∀ x ∈ U a, (eY (f x)).rep c ≠ 0 ∧
            ∀ j, MvPolynomial.eval (eX x).rep (Q j) ≠ 0 ∧
              (eY (f x)).rep j / (eY (f x)).rep c =
                MvPolynomial.eval (eX x).rep (P j) /
                  MvPolynomial.eval (eX x).rep (Q j)

/-- An embedded classical algebraic group of bounded complexity: multiplication and inversion
are bounded regular maps; the product uses the Segre embedding. -/
def HasAlgebraicGroupComplexity {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    {G : Type*} [Group G] (e : G → ℙ k (ι → k)) (M : ℕ) : Prop :=
  Function.Injective e ∧
    HasRegularMapComplexity (fun xy : G × G => segre (e xy.1) (e xy.2)) e
      (fun xy => xy.1 * xy.2) M ∧
    HasRegularMapComplexity e e (fun x => x⁻¹) M

/-- Algebraic subgroup complexity uses the induced projective embedding and the restricted
group operations; its image is Zariski closed in the ambient group. -/
def IsBoundedAlgebraicSubgroup {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    {G : Type*} [Group G] (e : G → ℙ k (ι → k)) (H : Subgroup G) (M : ℕ) : Prop :=
  IsZariskiClosedIn (e '' (H : Set G)) (Set.range e) ∧
    HasAlgebraicGroupComplexity (fun x : H => e x) M

/-- **Escape from algebraic subvarieties.** For each positive complexity bound `M`, there are
positive integers `m` and `M'`, depending only on `M`, that work over every algebraically closed
field and every embedded algebraic group of complexity at most `M`. If a symmetric subset `A`
contains the identity and its `m`-fold product set lies in a Zariski-closed subvariety `V` of
complexity at most `M`, then `A` lies in a Zariski-closed algebraic subgroup of complexity at most
`M'` contained in `V`. Equivalently, if no such subgroup contains the subgroup generated by `A`,
then `A ^ m` contains a point outside `V`.

Complexity is the classical quasiprojective and regular-map convention of Section 3 of
E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal.
21 (2011), 774–819, Lemma 3.11, <https://doi.org/10.1007/s00039-011-0122-y>.
See also A. Eskin, S. Mozes, and H. Oh, *On uniform exponential growth for linear groups*,
Invent. Math. 160 (2005), 1–30, Lemma 3.2, <https://doi.org/10.1007/s00222-004-0378-z>;
H. A. Helfgott, *Growth in SL₃(ℤ/pℤ)*, J. Eur. Math. Soc. 13 (2011), 761–851, Section 4.1,
<https://doi.org/10.4171/jems/267>. -/
theorem_wanted escape_from_subvarieties (M : ℕ) (_hM : 1 ≤ M) :
    ∃ m M' : ℕ, 1 ≤ m ∧ 1 ≤ M' ∧
      ∀ (k : Type*) [Field k] [IsAlgClosed k] (G : Type*) [Group G]
        (n : ℕ) (e : G → ℙ k (Fin (n + 1) → k))
        (_hG : HasAlgebraicGroupComplexity e M) (V A : Set G)
        (_hVclosed : IsZariskiClosedIn (e '' V) (Set.range e))
        (_hV : HasVarietyComplexity (e '' V) M)
        (_h1 : (1 : G) ∈ A) (_hsymm : A = A⁻¹),
        (A ^ m ⊆ V →
          ∃ H : Subgroup G, IsBoundedAlgebraicSubgroup e H M' ∧
            A ⊆ (H : Set G) ∧ (H : Set G) ⊆ V) ∧
        ((¬ ∃ H : Subgroup G, IsBoundedAlgebraicSubgroup e H M' ∧
            Subgroup.closure A ≤ H ∧ (H : Set G) ⊆ V) →
          ∃ x : G, x ∈ A ^ m ∧ x ∉ V)

end MathlibExt.GroupTheory.EscapeFromSubvarietiesWanted
