/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourCoordinates
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Cochains of based pairwise-neighbour coordinates

The alternating coface complex of the additive groups of the based coordinate rings has
coboundary the signed sum of polynomial substitutions along the cofaces. In each summand,
omitting a vertex is followed by subtracting the coordinates of the first retained vertex.
Relabeling the displacement coordinates gives compatible algebra maps in every simplex degree.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory
open scoped Simplicial

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] (ι : Type v)

/-- Forget multiplication in the cosimplicial commutative algebra of based coordinates. -/
abbrev additiveCosimplicial : CosimplicialObject AddCommGrpCat.{max u v} :=
  cosimplicial R ι ⋙ forget₂ (CommAlgCat R) CommRingCat ⋙ forget₂ CommRingCat RingCat ⋙
    forget₂ RingCat AddCommGrpCat

/-- The alternating coface complex on the based coordinate algebras. -/
abbrev rawCochains : CochainComplex AddCommGrpCat.{max u v} ℕ :=
  (alternatingCofaceMapComplex AddCommGrpCat).obj (additiveCosimplicial R ι)

/-- A coface substitutes the surviving coordinates, rebased at the first surviving vertex. -/
abbrev cofaceSubstitution {n : ℕ} (i : Fin (n + 2)) :
    CoordinateRing R n ι →ₐ[R] CoordinateRing R (n + 1) ι :=
  reindex R (SimplexCategory.δ i)

/-- A codegeneracy substitutes the vertices of the smaller simplex, repeating an adjacent vertex. -/
abbrev codegeneracySubstitution {n : ℕ} (i : Fin (n + 1)) :
    CoordinateRing R (n + 1) ι →ₐ[R] CoordinateRing R n ι :=
  reindex R (SimplexCategory.σ i)

/-- Each block coordinate becomes the difference between its retained vertex and the retained
vertex corresponding to zero. -/
lemma cofaceSubstitution_coord {n : ℕ} (i : Fin (n + 2)) (b : Fin n) (j : ι) :
    cofaceSubstitution R ι i (coord R b j) =
      vertex R (i.succAbove b.succ) j - vertex R (i.succAbove 0) j :=
  reindex_coord R (SimplexCategory.δ i) b j

/-- Each block coordinate under codegeneracy is the difference of the two vertex coordinates
selected by `predAbove`, the order-preserving surjection that identifies adjacent vertices. -/
lemma codegeneracySubstitution_coord {n : ℕ} (i : Fin (n + 1)) (b : Fin (n + 1)) (j : ι) :
    codegeneracySubstitution R ι i (coord R b j) =
      vertex R (i.predAbove b.succ) j - vertex R (i.predAbove 0) j :=
  reindex_coord R (SimplexCategory.σ i) b j

/-- A coface on a quotient class evaluates its polynomial at the differences of retained
vertices, including the subtraction of the new base on the face omitting vertex zero. -/
lemma cofaceSubstitution_mk {n : ℕ} (i : Fin (n + 2)) (p : MvPolynomial (Fin n × ι) R) :
    cofaceSubstitution R ι i (Ideal.Quotient.mkₐ R (relationIdeal R n ι) p) =
      MvPolynomial.aeval (fun bj : Fin n × ι ↦
        vertex R (i.succAbove bj.1.succ) bj.2 - vertex R (i.succAbove 0) bj.2) p := by
  have h : (cofaceSubstitution R ι i).comp (Ideal.Quotient.mkₐ R (relationIdeal R n ι)) =
      MvPolynomial.aeval (fun bj : Fin n × ι ↦
        vertex R (i.succAbove bj.1.succ) bj.2 - vertex R (i.succAbove 0) bj.2) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨b, j⟩
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact cofaceSubstitution_coord R ι i b j
  exact DFunLike.congr_fun h p

/-- The raw differential is the sum of the actual rebased cofaces with signs `(-1)^i`. -/
lemma raw_d_apply (n : ℕ) (f : CoordinateRing R n ι) :
    (rawCochains R ι).d n (n + 1) f =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cofaceSubstitution R ι i f := by
  let D := additiveCosimplicial R ι
  have hd : (rawCochains R ι).d n (n + 1) = AlternatingCofaceMapComplex.objD D n :=
    CochainComplex.of_d (fun k ↦ D.obj ⦋k⦌) (AlternatingCofaceMapComplex.objD D) n
  rw [hd, AlternatingCofaceMapComplex.objD]
  let evaluate : (D.obj ⦋n⦌ ⟶ D.obj ⦋n + 1⦌) →+ CoordinateRing R (n + 1) ι :=
    (AddMonoidHom.eval f).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
  change evaluate (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • D.δ i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

/-- On a polynomial representative the raw coboundary is the signed sum of the rebased
polynomial evaluations, in every degree. -/
lemma raw_d_mk (n : ℕ) (p : MvPolynomial (Fin n × ι) R) :
    (rawCochains R ι).d n (n + 1) (Ideal.Quotient.mkₐ R (relationIdeal R n ι) p) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        MvPolynomial.aeval (fun bj : Fin n × ι ↦
          vertex R (i.succAbove bj.1.succ) bj.2 - vertex R (i.succAbove 0) bj.2) p := by
  rw [raw_d_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x : CoordinateRing R (n + 1) ι ↦ (-1 : ℤ) ^ (i : ℕ) • x)
    (cofaceSubstitution_mk R ι i p)

/-- The composite of consecutive raw coordinate coboundaries is zero. -/
lemma raw_d_squared (n : ℕ) :
    (rawCochains R ι).d n (n + 1) ≫ (rawCochains R ι).d (n + 1) (n + 2) = 0 :=
  (rawCochains R ι).d_comp_d n (n + 1) (n + 2)

/-- Evaluating a raw coboundary at a based tuple sums evaluations on the rebased faces of
that tuple with alternating signs, in any commutative `R`-algebra. -/
lemma lift_raw_d {A : Type*} [CommRing A] [Algebra R A] {n : ℕ}
    {p : Fin (n + 2) → ι → A} (hp : IsBasedPairwise p) (f : CoordinateRing R n ι) :
    lift (R := R) hp ((rawCochains R ι).d n (n + 1) f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        lift (R := R) (hp.rebase i.succAbove) f := by
  rw [raw_d_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  congr 1
  change ((lift (R := R) hp).comp (cofaceSubstitution R ι i)) f = _
  congr 1
  apply algHom_ext
  intro b j
  simp only [AlgHom.comp_apply, cofaceSubstitution_coord, map_sub, lift_vertex, lift_coord]

variable {ι} {κ : Type v}

/-- A function on coordinate labels induces an algebra map in each degree, sending the label
`j` in every displacement block to `h j` in the same block. -/
def relabel (h : ι → κ) (n : ℕ) : CoordinateRing R n ι →ₐ[R] CoordinateRing R n κ :=
  lift (p := fun vertexIndex j ↦ vertex R vertexIndex (h j))
    ⟨fun j ↦ vertex_zero R (h j), fun a b i j ↦
      (vertex_isBasedPairwise R n κ).difference_mul a b (h i) (h j)⟩

/-- Relabeling sends a generator in block `b` with label `j` to the generator with label `h j`. -/
@[simp] lemma relabel_coord (h : ι → κ) {n : ℕ} (b : Fin n) (j : ι) :
    relabel R h n (coord R b j) = coord R b (h j) :=
  lift_coord _ b j

/-- Relabeling preserves the vertex and substitutes the label in its coordinate. -/
@[simp] lemma relabel_vertex (h : ι → κ) {n : ℕ} (w : Fin (n + 1)) (j : ι) :
    relabel R h n (vertex R w j) = vertex R w (h j) :=
  lift_vertex _ w j

/-- Coordinate relabeling commutes with every simplex map, not only with the cofaces. -/
def relabelCosimplicial (h : ι → κ) : cosimplicial R ι ⟶ cosimplicial R κ where
  app K := CommAlgCat.ofHom (relabel R h K.len)
  naturality _ _ θ := by
    apply CommAlgCat.hom_ext
    apply algHom_ext
    intro b j
    change relabel R h _ (reindex R θ (coord R b j)) =
      reindex R θ (relabel R h _ (coord R b j))
    simp only [reindex_coord, relabel_coord, map_sub, relabel_vertex]

/-- Coordinate relabeling induces a map of the actual alternating coface complexes. -/
def relabelRawCochains (h : ι → κ) : rawCochains R ι ⟶ rawCochains R κ :=
  (alternatingCofaceMapComplex AddCommGrpCat).map <|
    Functor.whiskerRight (relabelCosimplicial R h)
      (forget₂ (CommAlgCat R) CommRingCat ⋙ forget₂ CommRingCat RingCat ⋙
        forget₂ RingCat AddCommGrpCat)

/-- The degreewise map of raw cochains is the coordinate relabeling algebra map. -/
@[simp] lemma relabelRawCochains_f_apply (h : ι → κ) (n : ℕ) (f : CoordinateRing R n ι) :
    (relabelRawCochains R h).f n f = relabel R h n f := by rfl

end PairwiseNeighbour
