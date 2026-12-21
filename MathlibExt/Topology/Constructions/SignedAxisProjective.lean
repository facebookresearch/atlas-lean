/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.SignedAxisSphere
public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.Tactic

/-! # The signed-axis delta complex of real projective space -/
public noncomputable section

open Function Set Metric Topology Convexity
open scoped BigOperators
namespace SignedAxis
local notation "Ax" n:arg => Fin (n + 1)
local notation "Param" k:arg => StdSimplex ℝ (Ax k)
local notation "Ambient" n:arg => EuclideanSpace ℝ (Ax n)
local notation "Round" n:arg => Metric.sphere (0 : Ambient n) 1
local notation "Lines" n:arg => Projectivization ℝ (Ambient n)

/-- Projective faces: the signed faces whose first chosen axis has positive sign. -/
abbrev PFace (n k : ℕ) :=
  { F : Face n k // F.negative 0 = false }

namespace PFace
variable {n k l d : ℕ}

private def project (n : ℕ) : C(Round n, Lines n) :=
  ⟨fun x ↦ Projectivization.mk ℝ x.val (ne_zero_of_mem_unit_sphere x),
    Projectivization.continuous_mk continuous_subtype_val _⟩

private lemma project_onto (n : ℕ) : Surjective (project n) := fun p ↦
  Projectivization.exists_mk_sphere_eq p

private lemma proj_eq (x y : Round n) :
    project n x = project n y ↔ x = y ∨ x.val = -y.val := by
  change Projectivization.mk ℝ _ _ = Projectivization.mk ℝ _ _ ↔ _
  rw [Projectivization.mk_eq_mk_iff']; constructor
  · rintro ⟨a, h⟩; have eq := congrArg norm h
    rw [norm_smul, mem_sphere_zero_iff_norm.mp y.property,
      mem_sphere_zero_iff_norm.mp x.property, mul_one, Real.norm_eq_abs] at eq
    rcases (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).mp eq with rfl | rfl
    · exact .inl (Subtype.ext (by simpa using h.symm))
    · exact .inr (by simpa using h.symm)
  · rintro (rfl | e)
    · exact ⟨1, one_smul ..⟩
    · exact ⟨-1, by simpa using e.symm⟩

/-- The projective face of a signed face: `F` itself if its first sign is positive, and the opposite
face otherwise. -/
def representative (F : Face n k) : PFace n k :=
  if e : F.negative 0 = true then ⟨F.opposite, by simp [Face.opposite, e]⟩
  else ⟨F, by simpa using e⟩

lemma representative_val (F : Face n k) :
    (representative F).val = if F.negative 0 then F.opposite else F := by
  unfold representative; split_ifs <;> rfl

lemma representative_self (F : PFace n k) : representative F.val = F := by
  apply Subtype.ext; rw [representative_val, F.property]; rfl

lemma representative_opposite (F : Face n k) :
    representative F.opposite = representative F := by
  apply Subtype.ext
  rw [representative_val, representative_val]
  cases e : F.negative 0 <;> simp [Face.opposite, e]

private lemma double_flip (F : Face n k) : F.opposite.opposite = F := by
  cases F with
  | mk a s => simp [Face.opposite]

lemma representative_eq (F G : Face n k) :
    representative F = representative G ↔ F = G ∨ F = G.opposite := by
  constructor
  · intro h; have eq := congrArg Subtype.val h
    rw [representative_val, representative_val] at eq; split_ifs at eq with f g
    · left; have e := congrArg Face.opposite eq; simpa only [double_flip] using e
    · right; have e := congrArg Face.opposite eq; simpa only [double_flip] using e
    · exact .inr eq
    · exact .inl eq
  · rintro (rfl | rfl)
    · rfl
    · exact representative_opposite _

/-- The characteristic map of a projective face: its spherical chart followed by the map sending a
unit vector to its line. -/
def chart (F : PFace n k) : C(Param k, Lines n) :=
  (project n).comp F.val.chart

lemma chart_line (F : PFace n k) (w : Param k) :
    F.chart w =
      Projectivization.mk ℝ (F.val.chart w).val
        (ne_zero_of_mem_unit_sphere (F.val.chart w)) :=
  by unfold chart project; rfl

lemma sphere_quotient (F : Face n k) (w : Param k) :
    (representative F).chart w =
      Projectivization.mk ℝ (F.chart w).val (ne_zero_of_mem_unit_sphere (F.chart w)) := by
  change project n _ = project n _; apply (proj_eq ..).mpr; rw [representative_val]
  split_ifs
  · exact .inr (Face.chart_opposite F w)
  · exact .inl rfl

lemma chart_eq_iff (F : PFace n k) (G : PFace n l) (u : Param k) (v : Param l) :
    F.chart u = G.chart v ↔
      F.val.chart u = G.val.chart v ∨ F.val.chart u = G.val.opposite.chart v := by
  change project n _ = project n _ ↔ _; rw [proj_eq]; apply or_congr_right; constructor
  · intro h; exact Subtype.ext (h.trans (G.val.chart_opposite v).symm)
  · intro h; exact (congrArg Subtype.val h).trans (G.val.chart_opposite v)

lemma chart_embedding (F : PFace n k) : IsEmbedding F.chart := by
  apply IsClosedEmbedding.isEmbedding; apply F.chart.continuous.isClosedEmbedding
  intro x y e; rcases (chart_eq_iff F F x y).mp e with h | h
  · exact F.val.chart_embedding.injective h
  · exact
      StdSimplex.map_injective F.val.axes.injective
        (Face.chart_weights (G := F.val.opposite) h)

/-- The face of a projective face selected by `e`: the restricted signed face, with all its signs
reversed when its new first sign is negative. -/
def restrict (F : PFace n k) (e : Ax l ↪o Ax k) : PFace n l :=
  representative (F.val.restrict e)

/-- **A projective face changes all retained signs when its new first sign is negative.**

Use the representative of a signed simplex whose first axis has positive sign. Restrict to an
ordered sublist of axes. If the first retained axis was negative, reverse every retained sign;
otherwise retain the signs as they were. In particular, deleting the original first vertex
is not always a literal deletion of its sign.

Source: Derived here for the quotient construction posed as an exercise in A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition, §2.1, Exercise 3, printed
p. 131 (not read; unverified), and the face-order convention on printed p. 103
(not read; unverified). -/
lemma face_sign (F : PFace n k) (e : Ax l ↪o Ax k) (i : Ax l) :
    (F.restrict e).val.negative i =
      if F.val.negative (e 0) then !(F.val.negative (e i)) else F.val.negative (e i) := by
  unfold restrict; rw [representative_val]
  by_cases h : F.val.negative (e 0) = true <;> simp [Face.restrict, Face.opposite, h]

lemma face_chart (F : PFace n k) (e : Ax l ↪o Ax k) (w : Param l) :
    (F.restrict e).chart w = F.chart (w.map e) := by
  rw [restrict, sphere_quotient]
  exact congrArg (project n) (F.val.chart_face e w)

private lemma rep_restr (F : Face n k) (e : Ax l ↪o Ax k) :
    restrict (representative F) e = representative (F.restrict e) := by
  unfold restrict
  rw [representative_val]; split_ifs
  · exact representative_opposite (F.restrict e)
  · rfl

lemma restrict_comp (F : PFace n k) (e : Ax l ↪o Ax k) (g : Ax d ↪o Ax l) :
    (F.restrict e).restrict g = F.restrict (g.trans e) :=
  rep_restr _ _

lemma restrict_id (F : PFace n k) : F.restrict (.refl _) = F :=
  representative_self F

private def codes (n k : ℕ) : PFace n k ≃ (Ax k ↪o Ax n) × (Fin k → Bool) where
  toFun F := (F.val.axes, fun i ↦ F.val.negative i.succ)
  invFun a := ⟨⟨a.1, Fin.cases false a.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨a, s⟩, h⟩; apply Subtype.ext
    change Face.mk a (Fin.cases false (fun j : Fin k ↦ s j.succ)) = Face.mk a s
    apply congrArg (Face.mk a); funext i; refine Fin.cases h.symm (fun _ ↦ rfl) i
  right_inv := fun _ ↦ rfl

/-- **The signed-axis decomposition of real projective space has an explicit face count.**

For all $n,k\geq 0$, the number of projective $k$-simplex labels is
$2^k\binom{n+1}{k+1}$. Choose $k+1$ coordinate axes in increasing order and choose signs for
all but their first axis. Requiring the first sign to be positive accounts for antipodal pairs.

Source: Derived here for the construction posed as an exercise in A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition, §2.1, Exercise 3, printed
p. 131 (not read; unverified). -/
lemma cell_count (n k : ℕ) : Nat.card (PFace n k) = 2 ^ k * (n + 1).choose (k + 1) := by
  rw [Nat.card_congr (codes n k), Nat.card_prod, Nat.card_fun, Face.axis_count]
  simp [Nat.mul_comm]

end PFace
/-- Open-cell data on projective space: a dimension $k$, a projective face of dimension $k$, and
barycentric weights that are all positive. -/
@[expose]
def POpenPoint (n : ℕ) :=
  Σ k, Σ _ : PFace n k, { w : Param k // ∀ i, 0 < w.weights i }

/-- The line given by open-cell data: the chart of its projective face at its weights. -/
@[expose]
def linePoint {n : ℕ} (x : POpenPoint n) : Lines n :=
  x.2.1.chart x.2.2.val

namespace PFace
variable {n : ℕ}

private lemma all_points : Surjective (@linePoint n) := by
  intro y
  obtain ⟨x, rfl⟩ := project_onto n y
  obtain ⟨⟨k, F, w, hw⟩, rfl⟩ := (sphere_open_cells n).2 x
  exact ⟨⟨k, representative F, ⟨w, hw⟩⟩, sphere_quotient F w⟩

-- Lift equality of two projective open points to equal or opposite spherical points.
-- Canonical signs then remove the global ambiguity without changing the coordinates.
private def forgetSign (x : POpenPoint n) : OpenPoint n :=
  ⟨x.1, x.2.1.val, x.2.2⟩

private def canonical (x : OpenPoint n) : POpenPoint n :=
  ⟨x.1, representative x.2.1, x.2.2⟩

private lemma canonical_forget (x : POpenPoint n) : canonical (forgetSign x) = x := by
  rcases x with ⟨k, F, u⟩; unfold canonical forgetSign; dsimp only
  rw [representative_self]

private lemma unique_point : Injective (@linePoint n) := by
  intro x y e; rcases (chart_eq_iff _ _ _ _).mp e with h | h
  · have eq : forgetSign x = forgetSign y := (sphere_open_cells n).1 h
    exact
      (canonical_forget x).symm.trans
        ((congrArg canonical eq).trans (canonical_forget y))
  · let b : OpenPoint n := ⟨y.1, y.2.1.val.opposite, y.2.2⟩
    have eq : forgetSign x = b := (sphere_open_cells n).1 h
    have eq' : canonical b = y := by
      unfold canonical; dsimp only [b]
      rw [representative_opposite, representative_self]; rcases y with ⟨k, F, u⟩; rfl
    exact (canonical_forget x).symm.trans ((congrArg canonical eq).trans eq')

end PFace
lemma projective_open_cells (n : ℕ) : Bijective (@linePoint n) :=
  ⟨PFace.unique_point, PFace.all_points⟩

lemma projective_weak_topology {n : ℕ} (U : Set (Lines n)) :
    IsOpen U ↔ ∀ k (F : PFace n k), IsOpen (F.chart ⁻¹' U) := by
  constructor
  · intro h k F; exact h.preimage F.chart.continuous
  · intro h
    have q : IsQuotientMap (PFace.project n) :=
      IsQuotientMap.of_surjective_continuous (PFace.project_onto n)
        (PFace.project n).continuous
    apply q.isOpen_preimage.mp; apply (sphere_weak_topology _).mpr; intro k F
    convert h k (PFace.representative F) using 1; ext w
    change PFace.project n (F.chart w) ∈ U ↔ (PFace.representative F).chart w ∈ U
    rw [PFace.sphere_quotient]; rfl

section Semisimplicial
open CategoryTheory
variable {n k l : ℕ}

lemma PFace.face_axes (F : PFace n k) (e : Ax l ↪o Ax k) :
    (F.restrict e).val.axes = e.trans F.val.axes := by
  unfold PFace.restrict
  rw [PFace.representative_val]; split_ifs <;> rfl

lemma PFace.vertex_line (F : PFace n k) (i : Ax k) :
    F.chart (.single i) =
      Projectivization.mk ℝ (EuclideanSpace.single (F.val.axes i) (1 : ℝ)) (by simp) := by
  rw [PFace.chart_line, Projectivization.mk_eq_mk_iff', F.val.axis_vertex]; split_ifs
  · exact ⟨-1, neg_one_smul ..⟩
  · exact ⟨1, one_smul ..⟩

/-- The semi-simplicial set of spherical face labels: in degree $k$ the signed faces of dimension
$k$, with face maps given by `Face.restrict`. -/
@[expose]
def sphereLabels (n : ℕ) : SemiSimplexCategoryᵒᵖ ⥤ Type where
  obj a := Face n a.unop.len
  map f := ↾(fun F ↦ F.restrict (SemiSimplexCategory.homEquiv f.unop))
  map_id a := by ext F; rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro F
    change F.restrict (SemiSimplexCategory.homEquiv (f ≫ g).unop) = _
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]; rfl

/-- The semi-simplicial set of projective face labels: in degree $k$ the projective faces of
dimension $k$, with face maps given by `PFace.restrict`. -/
@[expose]
def lineLabels (n : ℕ) : SemiSimplexCategoryᵒᵖ ⥤ Type where
  obj a := PFace n a.unop.len
  map f := ↾(fun F ↦ F.restrict (SemiSimplexCategory.homEquiv f.unop))
  map_id a := by apply ConcreteCategory.hom_ext; intro F; exact F.restrict_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro F
    change F.restrict (SemiSimplexCategory.homEquiv (f ≫ g).unop) = _
    rw [unop_comp, SemiSimplexCategory.homEquiv_comp]; exact (F.restrict_comp _ _).symm

/-- The map from spherical to projective face labels sending each signed face to
`PFace.representative`. -/
def orbitLabels (n : ℕ) : sphereLabels n ⟶ lineLabels n where
  app a := ↾(fun F ↦ PFace.representative F)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro F; exact (PFace.rep_restr F _).symm

lemma orbit_label_apply (F : Face n k) :
    (orbitLabels n).app (Opposite.op (SemiSimplexCategory.mk k)) F = PFace.representative F := by
  unfold orbitLabels; rfl

/-- **Simultaneous reversal gives exactly the same projective simplex label.**

The degreewise projection from the signed sphere labels to the real projective labels sends
two labels to the same one exactly when they agree or are obtained from each other by
reversing every sign. The axis list keeps its order in both cases.

Source: Derived here for the antipodal quotient posed as an exercise in A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition, §2.1, Exercise 3, printed
p. 131 (not read; unverified). -/
lemma orbit_labels (F G : Face n k) :
    (orbitLabels n).app (Opposite.op (SemiSimplexCategory.mk k)) F =
        (orbitLabels n).app (Opposite.op (SemiSimplexCategory.mk k)) G ↔
      F = G ∨ F = G.opposite :=
  PFace.representative_eq F G

end Semisimplicial
/-- **Signed coordinate simplices give a delta complex on real projective space.**

In the space of real lines in $(n+1)$-dimensional Euclidean space, the open signed-axis
simplices with their first sign positive partition the space, each closed simplex chart is
an embedding, and its restrictions to ordered faces agree with the corresponding charts.
A set of lines is open exactly when all chart preimages are open. There are
$2^k\binom{n+1}{k+1}$ simplices of dimension $k$.

Source: The quotient delta complex is posed as an exercise in A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition, §2.1, Exercise 3, printed
p. 131 (not read; unverified); the three defining conditions are on printed p. 103
(not read; unverified). The dimension count is derived here. -/
lemma projective_delta_complex (n : ℕ) :
    Bijective (@linePoint n) ∧
      (∀ k (F : PFace n k), IsEmbedding F.chart) ∧
        (∀ k l (F : PFace n k) (e : Ax l ↪o Ax k) (w : Param l),
            (F.restrict e).chart w = F.chart (w.map e)) ∧
          (∀ U : Set (Projectivization ℝ (EuclideanSpace ℝ (Fin (n + 1)))),
              IsOpen U ↔ ∀ k (F : PFace n k), IsOpen (F.chart ⁻¹' U)) ∧
            ∀ k, Nat.card (PFace n k) = 2 ^ k * (n + 1).choose (k + 1) :=
  ⟨projective_open_cells n, fun _ F ↦ F.chart_embedding, fun _ _ F e w ↦
    F.face_chart e w, projective_weak_topology, PFace.cell_count n⟩

end SignedAxis
