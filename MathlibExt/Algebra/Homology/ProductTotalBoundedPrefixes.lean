/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.FiniteSupportedPrefix
public import MathlibExt.Algebra.Homology.ProductTotalNatRows
public import MathlibExt.Algebra.Homology.CountableProductPrefixCoherence
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Bounded original product-total prefix charts

Let $M$ be an integer bicomplex in $C^{\mathrm{op}}$, zero for negative
second degree and for first degree below $b$. In total degree $n$, the
original factors with resolution degree $r>n-b$ are zero. The original
finite-prefix projection therefore becomes an isomorphism once its length
is greater than $n-b$.

These are actual original projections and zero extensions. Their local
homology comparisons require only finitely many supported terms, without
exactness of countable products or a bound on resolution length.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
variable (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "diag" => productTotalNatDiagonal M
local notation "early" => productTotalNatEarlier M
local notation "rows" => productTotalNatDifferential_rows M hneg

/-- **The original zero tail in one total degree.** Lower first-axis
support makes every original factor with $r\ge N>n-b$ a zero object.

Source: derived here.
-/
include hbelow in
lemma productTotalNatFamily_isZero_tail (n : ℤ) (N : ℕ)
    (hN : n - bound < (N : ℤ)) (r : ℕ) (hr : N ≤ r) :
    IsZero (productTotalNatFamily M n r) :=
  (hbelow (n - (r : ℤ)) (r : ℤ) (by omega)).unop

/-- **The actual full total term is zero below the same bound.** This
uses only its original limiting product chart and the original zero cells.

Source: derived here.
-/
include hneg hbelow in
lemma productTotalOriginalTerm_isZero_of_lt (n : ℤ) (hn : n < bound) : IsZero (K.X n) := by
  letI : HasProduct (productTotalNatFamily M n) := productTotalNatHasProduct M hneg n
  apply (Pi.isZero_product_of_isZero_factors (productTotalNatFamily M n)
    (fun r => (hbelow (n - (r : ℤ)) (r : ℤ) (by omega)).unop)).of_iso
  exact productTotalNatTermIso M hneg n

/-- **The original finite-prefix term chart.** Its hom is exactly the
original degree-$n$ prefix projection and its inverse exactly the original
zero extension through the native product chart.

Source: derived here.
-/
include hbelow in
def productTotalBoundedPrefixTermIso (N : ℕ) (n : ℤ) (hN : n - bound < (N : ℤ)) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    K.X n ≅ ∏ᶜ (fun r : Fin N => productTotalNatFamily M n r.val) := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  exact χ n ≪≫ Pi.finiteSupportedPrefixIso (X n) N
    (productTotalNatFamily_isZero_tail M bound hbelow n N hN)

/-- **The original prefix projection component.** The earned term chart
has the original prefix projection as its hom, with no supplied map premise.

Source: derived here.
-/
lemma productTotalBoundedPrefixTermIso_hom (N : ℕ) (n : ℤ)
    (hN : n - bound < (N : ℤ)) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    (productTotalBoundedPrefixTermIso M hneg bound hbelow N n hN).hom =
      (countableProductPrefixProjection K X χ diag early rows N).f n := by
  rfl

/-- **The original prefix projection is locally a homology isomorphism.**
A length greater than $n+1-b$ captures the original term in degrees $n,n+1$;
the previous component is already epimorphic. The native short-complex
homology comparison then gives the actual degree-$n$ isomorphism.

Source: derived here.
-/
include hbelow in
lemma productTotalBoundedPrefix_homology_isIso (N : ℕ) (n : ℤ)
    (hN : n + 1 - bound < (N : ℤ)) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    IsIso (homologyMap (countableProductPrefixProjection K X χ diag early rows N) n) := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  let p := countableProductPrefixProjection K X χ diag early rows N
  let e0 := productTotalBoundedPrefixTermIso M hneg bound hbelow N n (by omega)
  let e1 := productTotalBoundedPrefixTermIso M hneg bound hbelow N (n + 1) hN
  letI : IsIso (p.f n) := by
    change IsIso e0.hom
    infer_instance
  letI : IsIso (p.f (n + 1)) := by
    change IsIso e1.hom
    infer_instance
  letI : Epi (p.f (n - 1)) := by
    change Epi ((χ (n - 1)).hom ≫ Pi.finitePrefixProjection N (X (n - 1)))
    infer_instance
  change IsIso (ShortComplex.homologyMap ((shortComplexFunctor C (.up ℤ) n).map p))
  apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
  · simpa only [shortComplexFunctor, shortComplexFunctor', CochainComplex.prev] using
      (inferInstance : Epi (p.f (n - 1)))
  · exact inferInstanceAs (IsIso (p.f n))
  · simpa only [shortComplexFunctor, shortComplexFunctor', CochainComplex.next] using
      (inferInstance : Mono (p.f (n + 1)))

/-- **Local invertibility of the actual successor bonding map.** Both
original projections capture degree-$n$ homology at a sufficiently large
cutoff, so their original restriction map is invertible in that degree.

Source: derived here.
-/
include hbelow in
lemma productTotalBoundedPrefixRestriction_homology_isIso (N : ℕ) (n : ℤ)
    (hN : n + 1 - bound < (N : ℤ)) :
    letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
      fun i => productTotalNatHasProduct M hneg i
    IsIso (homologyMap
      (countableProductPrefixRestriction K X χ diag early rows N (N + 1) (Nat.le_succ N)) n) := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  let p0 := countableProductPrefixProjection K X χ diag early rows N
  let p1 := countableProductPrefixProjection K X χ diag early rows (N + 1)
  let r := countableProductPrefixRestriction K X χ diag early rows N (N + 1) (Nat.le_succ N)
  letI := productTotalBoundedPrefix_homology_isIso M hneg bound hbelow N n hN
  letI := productTotalBoundedPrefix_homology_isIso M hneg bound hbelow (N + 1) n (by omega)
  have h : homologyMap p1 n ≫ homologyMap r n = homologyMap p0 n := by
    rw [← homologyMap_comp, countableProductPrefixProjection_restriction]
  let e : K.homology n ≅ (countableProductPrefix K X χ diag early rows N).homology n :=
    asIso (homologyMap p0 n)
  have hr : homologyMap r n = inv (homologyMap p1 n) ≫ e.hom := by
    apply (cancel_epi (homologyMap p1 n)).1
    simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using h
  rw [hr]
  infer_instance

end HomologicalComplex₂
