/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Convenient.StdSimplexMinimalFace
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Tactic

/-! # Signed coordinate simplices on a round sphere -/
public noncomputable section

open Function Set Metric Topology Convexity NormedSpace CategoryTheory
open scoped BigOperators
namespace SignedAxis
local notation "Ax" n:arg => Fin (n + 1)
local notation "Param" k:arg => StdSimplex ℝ (Ax k)
local notation "Ambient" n:arg => EuclideanSpace ℝ (Ax n)
local notation "Round" n:arg => Metric.sphere (0 : Ambient n) 1

/-- A signed face of dimension $k$ on the sphere in $\mathbb R^{n+1}$: an increasing choice of
$k+1$ coordinate axes (`axes`) and, for each chosen axis, whether its sign is negative
(`negative`). -/
structure Face (n k : ℕ) where
  axes : Ax k ↪o Ax n
  negative : Ax k → Bool

namespace Face
variable {n k l : ℕ}

/-- The face with the same axes and every sign reversed. -/
@[expose]
def opposite (F : Face n k) : Face n k :=
  ⟨F.axes, fun i ↦ !(F.negative i)⟩

/-- The face of `F` selected by an order embedding `e`: the axes `F.axes (e i)` with their signs. -/
@[expose]
def restrict (F : Face n k) (e : Ax l ↪o Ax k) : Face n l :=
  ⟨e.trans F.axes, fun i ↦ F.negative (e i)⟩

lemma no_fixed (F : Face n k) : F.opposite ≠ F := by
  intro h
  have e := congrArg (fun A : Face n k ↦ A.negative 0) h
  change (!(F.negative 0)) = F.negative 0 at e; cases F.negative 0 <;> simp_all

private def twist (b : Bool) (x : ℝ) : ℝ :=
  if b then -x else x

private lemma twist_abs (b : Bool) (x : ℝ) (h : 0 ≤ x) : |twist b x| = x := by
  cases b <;> simp [twist, abs_of_nonneg h]

private def chooseSign (F : Face n k) (j : Ax n) : Bool := by
  classical exact if h : ∃ i, F.axes i = j then F.negative h.choose else false

private lemma own (F : Face n k) (i : Ax k) : chooseSign F (F.axes i) = F.negative i := by
  classical
  unfold chooseSign
  rw [dite_eq_left (show ∃ u, F.axes u = F.axes i from ⟨i, rfl⟩)]
  apply congrArg F.negative
  exact F.axes.injective ((show ∃ u, F.axes u = F.axes i from ⟨i, rfl⟩).choose_spec)

private lemma map_here (e : Ax k ↪o Ax n) (w : Param k) (i : Ax k) :
    (w.map e).weights (e i) = w.weights i :=
  Finsupp.mapDomain_apply_of_injective e.injective w.weights i

private lemma map_else (e : Ax k ↪o Ax n) (w : Param k) (j : Ax n) (h : j ∉ range e) :
    (w.map e).weights j = 0 :=
  Finsupp.mapDomain_of_notMem_range w.weights j h

/-- The signed vector of barycentric weights `w`: the weight of the $i$th chosen axis, with the sign
of that axis, in the coordinate `F.axes i`, and zero in the other coordinates. -/
def vector (F : Face n k) (w : Param k) : Ambient n :=
  WithLp.toLp 2 (fun j ↦ twist (chooseSign F j) ((w.map F.axes).weights j))

lemma coord (F : Face n k) (w : Param k) (i : Ax k) :
    F.vector w (F.axes i) = (if F.negative i then -w.weights i else w.weights i) := by
  change twist (chooseSign F _) _ = _; rw [own, map_here]; rfl

lemma outside (F : Face n k) (w : Param k) {j : Ax n} (h : j ∉ range F.axes) :
    F.vector w j = 0 := by change twist _ _ = 0; rw [map_else _ _ _ h]; simp [twist]

lemma abs_vector (F : Face n k) (w : Param k) (j : Ax n) :
    |F.vector w j| = (w.map F.axes).weights j :=
  twist_abs _ _ (StdSimplex.weights_nonneg _)

private lemma vec_cont (F : Face n k) : Continuous F.vector := by
  apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro j
  change
    Continuous (fun w : Param k ↦ twist (chooseSign F j) ((w.map F.axes).weights j))
  have h :=
    (StdSimplex.continuous_weights_apply ℝ j).comp (StdSimplex.continuous_map ℝ F.axes)
  unfold twist; split_ifs
  · exact h.neg
  · exact h

private def mass (x : Ambient n) : ℝ :=
  ∑ i, |x i|

private lemma mass_vector (F : Face n k) (w : Param k) : mass (F.vector w) = 1 := by
  unfold mass; simp_rw [abs_vector]; exact (w.map F.axes).total_of_fintype

private lemma mass_pos {x : Ambient n} (h : x ≠ 0) : 0 < mass x := by
  classical
  obtain ⟨i, ne⟩ : ∃ i, x i ≠ 0 := by by_contra! eq; apply h; ext i; exact eq i
  exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr ne⟩

private lemma mass_smul (a : ℝ) (x : Ambient n) : mass (a • x) = |a| * mass x := by
  unfold mass; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  exact abs_mul ..

private lemma vec_ne (F : Face n k) (w : Param k) : F.vector w ≠ 0 := by
  intro h
  have e := mass_vector F w; rw [h] at e; simp [mass] at e

private def unscale (x : Round n) : Ambient n :=
  (mass x.val)⁻¹ • x.val

private lemma unscale_norm (x : Round n) : NormedSpace.normalize (unscale x) = x.val :=
  (normalize_smul_of_pos (inv_pos.mpr (mass_pos (ne_zero_of_mem_unit_sphere x)))
        x.val).trans
    (normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property))

private lemma unit_mass (x : Round n) : mass (unscale x) = 1 := by
  have pos := mass_pos (ne_zero_of_mem_unit_sphere x)
  rw [unscale, mass_smul, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']

/-- The characteristic map of `F`: the radial normalization of `F.vector w`, a point of the unit
sphere. -/
def chart (F : Face n k) : C(Param k, Round n) :=
  ⟨fun w ↦
    ⟨NormedSpace.normalize (F.vector w),
      mem_sphere_zero_iff_norm.mpr (norm_normalize (vec_ne F w))⟩,
    by
    apply Continuous.subtype_mk
    exact
      (((vec_cont F).norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr (vec_ne F x))).smul
        (vec_cont F))⟩

lemma chart_value (F : Face n k) (w : Param k) :
    (F.chart w).val = NormedSpace.normalize (F.vector w) := by unfold chart; rfl

-- Inverting radial normalization on the unit ℓ¹ shell recovers all barycentric weights.
private lemma recover (F : Face n k) (w : Param k) : unscale (F.chart w) = F.vector w := by
  let v := F.vector w; have pos : 0 < ‖v‖ := norm_pos_iff.mpr (vec_ne F w)
  change (mass (‖v‖⁻¹ • v))⁻¹ • (‖v‖⁻¹ • v) = v
  rw [mass_smul, show mass v = 1 from mass_vector F w, abs_of_pos (inv_pos.mpr pos),
    mul_one, inv_inv, smul_smul, mul_inv_cancel₀ pos.ne', one_smul]

lemma chart_opposite (F : Face n k) (w : Param k) :
    (F.opposite.chart w).val = -(F.chart w).val := by
  change NormedSpace.normalize _ = -NormedSpace.normalize _; rw [← normalize_neg]
  congr 1; ext j; by_cases hj : j ∈ range F.axes
  · obtain ⟨i, rfl⟩ := hj
    change F.opposite.vector w (F.opposite.axes i) = -F.vector w (F.axes i)
    rw [coord, coord]; change (if !(F.negative i) then _ else _) = _
    cases F.negative i <;> simp
  · exact
      (outside F.opposite w hj).trans
        (by change (0 : ℝ) = -F.vector w j; rw [outside F w hj, neg_zero])

lemma chart_face (F : Face n k) (e : Ax l ↪o Ax k) (w : Param l) :
    (F.restrict e).chart w = F.chart (w.map e) := by
  apply Subtype.ext; change NormedSpace.normalize _ = NormedSpace.normalize _; congr 1
  ext j
  by_cases h : j ∈ range F.axes
  · obtain ⟨i, rfl⟩ := h; by_cases hi : i ∈ range e
    · obtain ⟨v, rfl⟩ := hi; change (F.restrict e).vector w ((F.restrict e).axes v) = _
      rw [coord, coord, map_here]; rfl
    · have ne : F.axes i ∉ range (F.restrict e).axes := fun ⟨u, h⟩ ↦
        hi ⟨u, F.axes.injective h⟩
      rw [outside _ _ ne, coord, map_else _ _ _ hi]; simp
  · have ne : j ∉ range (F.restrict e).axes := fun ⟨u, h'⟩ ↦ h ⟨e u, h'⟩
    rw [outside _ _ ne, outside _ _ h]

-- The absolute coordinates give a probability vector. Its minimal ordered face
-- already exists in the simplex library; only the signs must be recovered.
private def simplexOf (x : Round n) : Param n where
  weights := Finsupp.equivFunOnFinite.symm (fun j ↦ |unscale x j|)
  nonneg := fun _ ↦ abs_nonneg _
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; exact unit_mass x

private def asMap (e : Ax k ↪o Ax n) : SimplexCategory.mk k ⟶ SimplexCategory.mk n :=
  SimplexCategory.Hom.mk e.toOrderHom

private lemma mono (e : Ax k ↪o Ax n) : CategoryTheory.Mono (asMap e) :=
  SimplexCategory.mono_iff_injective.mpr e.injective

lemma chart_weights {F : Face n k} {G : Face n l} {u : Param k} {v : Param l}
    (h : F.chart u = G.chart v) : u.map F.axes = v.map G.axes := by
  have eq := congrArg unscale h; rw [recover, recover] at eq; apply StdSimplex.ext
  ext j; rw [← abs_vector, ← abs_vector, eq]

private lemma distinguish {a : ℝ} (h : 0 < a) {b c : Bool}
    (e : (if b then -a else a) = (if c then -a else a)) : b = c := by
  cases b <;> cases c <;> simp at * <;> linarith

private lemma sign_eq {F G : Face n k} (ea : F.axes = G.axes) (w : Param k)
    (pos : ∀ i, 0 < w.weights i) (h : F.chart w = G.chart w) : F = G := by
  have eq := congrArg unscale h; rw [recover, recover] at eq
  have es : F.negative = G.negative := by
    funext i
    have t := congrArg (fun v : Ambient n ↦ v (F.axes i)) eq
    change F.vector w (F.axes i) = G.vector w (F.axes i) at t
    rw [coord, ea, coord] at t; exact distinguish (pos i) t
  cases F; cases G; congr

lemma chart_embedding (F : Face n k) : IsEmbedding F.chart := by
  apply IsClosedEmbedding.isEmbedding; apply F.chart.continuous.isClosedEmbedding
  intro x y h; exact StdSimplex.map_injective F.axes.injective (chart_weights h)

end Face
/-- Open-cell data on the sphere: a dimension $k$, a face of dimension $k$, and barycentric weights
that are all positive. -/
@[expose]
def OpenPoint (n : ℕ) :=
  Σ k, Σ _ : Face n k, { w : Param k // ∀ i, 0 < w.weights i }

/-- The point of the sphere given by open-cell data: the chart of its face at its weights. -/
@[expose]
def openPoint {n : ℕ} (a : OpenPoint n) : Round n :=
  a.2.1.chart a.2.2.val

namespace Face
variable {n : ℕ}

private lemma exists_open (x : Round n) : ∃ a : OpenPoint n, openPoint a = x := by
  let b := simplexOf x
  obtain ⟨k, φ, hφ, q, hq, eq⟩ := StdSimplex.exists_support_face_mono b
  let e : Ax k ↪o Ax n :=
    OrderEmbedding.ofStrictMono φ.toOrderHom
      (φ.toOrderHom.monotone.strictMono_of_injective
        (SimplexCategory.mono_iff_injective.mp hφ))
  let F : Face n k := ⟨e, fun i ↦ decide (unscale x (e i) < 0)⟩
  have qeq : q.map e = b := eq
  have wq (j : Ax n) : (q.map e).weights j = |unscale x j| :=
    congrArg (fun z : Param n ↦ z.weights j) qeq
  have ev : F.vector q = unscale x := by
    ext j; by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj; have a := wq (e i); rw [map_here] at a
      change F.vector q (F.axes i) = _; rw [coord, a]
      change (if decide (unscale x (e i) < 0) then _ else _) = _
      by_cases h : unscale x (e i) < 0
      · simp [h, abs_of_neg h]
      · simp [h, abs_of_nonneg (le_of_not_gt h)]
    · have a := wq j; rw [map_else e q j hj] at a
      exact (outside F q hj).trans (abs_eq_zero.mp a.symm).symm
  refine ⟨⟨k, F, ⟨q, hq⟩⟩, Subtype.ext ?_⟩
  change NormedSpace.normalize (F.vector q) = x.val; rw [ev, unscale_norm]

private lemma open_inj : Injective (@openPoint n) := by
  rintro ⟨k, F, u, hu⟩ ⟨l, G, v, hv⟩ h; change F.chart u = G.chart v at h
  have w := chart_weights h
  obtain ⟨kl, eq⟩ :=
    StdSimplex.supportFace_eq (mono F.axes) hu rfl (mono G.axes) hv w.symm
  subst l; have ea : F.axes = G.axes := by ext i; exact congrArg Fin.val (eq i)
  have uv := StdSimplex.map_injective G.axes.injective (ea ▸ w); subst v
  have aa := sign_eq ea u hu h; subst G; rfl

end Face
/-- **Open signed coordinate simplices partition the round sphere.**

For each dimension, choose an increasing list of axes, one sign for each axis, and strictly
positive barycentric coordinates. Radial normalization of the resulting signed vector gives a
bijection from these data to the unit sphere. Both the signed face and the coordinates are
unique, including when the sphere has dimension zero.

Source: The sphere construction is posed as an exercise in A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition, §2.1, Exercise 3, printed
p. 131 (not read; unverified); the open-simplex condition is given on printed p. 103
(not read; unverified). -/
lemma sphere_open_cells (n : ℕ) : Bijective (@openPoint n) :=
  ⟨Face.open_inj, Face.exists_open⟩

private def full (n : ℕ) (s : Ax n → Bool) : Face n n :=
  ⟨.refl _, s⟩

private def atlasMap (n : ℕ) : C(Σ _ : Ax n → Bool, Param n, Round n) :=
  ⟨fun a ↦ (full n a.1).chart a.2,
    continuous_sigma (fun s ↦ ((full n s).chart).continuous)⟩

private lemma full_onto (n : ℕ) : Surjective (atlasMap n) := by
  intro x; obtain ⟨⟨k, F, u, hu⟩, rfl⟩ := (sphere_open_cells n).2 x
  let s := Face.chooseSign F; let H := full n s
  have eq : H.restrict F.axes = F := by
    cases F with
    | mk a b => simp only [Face.restrict, H, full]; congr; funext i; exact Face.own _ i
  exact
    ⟨⟨s, u.map F.axes⟩,
      (H.chart_face F.axes u).symm.trans (congrArg (fun G : Face n k ↦ G.chart u) eq)⟩

lemma sphere_weak_topology {n : ℕ} (U : Set (Round n)) :
    IsOpen U ↔ ∀ k (F : Face n k), IsOpen (F.chart ⁻¹' U) := by
  constructor
  · intro h k F; exact h.preimage F.chart.continuous
  · intro h
    have q : IsQuotientMap (atlasMap n) :=
      IsQuotientMap.of_surjective_continuous (full_onto n) (atlasMap n).continuous
    apply q.isOpen_preimage.mp; exact isOpen_sigma_iff.mpr (fun s ↦ h _ (full n s))

namespace Face
variable {n k : ℕ}

private def orderedSubsets (n k : ℕ) :
    (Ax k ↪o Ax n) ≃ { s : Finset (Ax n) // s.card = k + 1 } where
  toFun f := ⟨Finset.univ.map f.toEmbedding, by simp⟩
  invFun s := s.val.orderEmbOfFin s.property
  left_inv f := by
    dsimp only
    exact
      (Finset.orderEmbOfFin_unique' _
          (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).symm
  right_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ _ _)

lemma axis_count (n k : ℕ) : Nat.card (Ax k ↪o Ax n) = (n + 1).choose (k + 1) := by
  rw [Nat.card_congr (orderedSubsets n k), Nat.card_eq_fintype_card,
    Fintype.card_finset_len]
  simp

private def labels (n k : ℕ) : Face n k ≃ (Ax k ↪o Ax n) × (Ax k → Bool) :=
  ⟨fun F ↦ (F.axes, F.negative), fun f ↦ ⟨f.1, f.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance finiteFaces (n k : ℕ) : Finite (Face n k) :=
  Finite.of_injective (labels n k) (labels n k).injective

lemma dim_le (F : Face n k) : k ≤ n := by
  have h := Fintype.card_le_of_injective F.axes F.axes.injective
  simpa using h

lemma face_count (n k : ℕ) :
    Nat.card (Face n k) = 2 ^ (k + 1) * (n + 1).choose (k + 1) := by
  rw [Nat.card_congr (labels n k), Nat.card_prod, Nat.card_fun, axis_count]
  simp [Nat.mul_comm]

/-- **The vertices of a spherical signed simplex are the signed coordinate vectors.**

In a face with strictly increasing coordinate indices and one sign chosen per index, the chart
sends the $i$th standard vertex to its specified positive or negative coordinate unit vector.

Source: The prescribed vertices are part of the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition, §2.1, Exercise
3, printed p. 131 (not read; unverified). -/
lemma axis_vertex (F : Face n k) (i : Ax k) :
    (F.chart (.single i)).val =
      (if F.negative i then -(EuclideanSpace.single (F.axes i) (1 : ℝ))
      else EuclideanSpace.single (F.axes i) 1) := by
  classical
  let v := EuclideanSpace.single (F.axes i) (1 : ℝ)
  have ev : F.vector (.single i) = (if F.negative i then -v else v) := by
    ext j; by_cases hj : j ∈ range F.axes
    · obtain ⟨a, rfl⟩ := hj; rw [coord]; by_cases eq : a = i
      · subst a; cases h : F.negative i <;> simp [v, StdSimplex.single]
      · have ne : F.axes a ≠ F.axes i := F.axes.injective.ne eq
        cases h : F.negative i <;>
          simp [v, StdSimplex.single, eq, ne]
    · have ne : j ≠ F.axes i := fun e ↦ hj ⟨i, e.symm⟩; rw [outside _ _ hj]
      cases h : F.negative i <;> simp [v, ne]
  change NormedSpace.normalize _ = _; rw [ev]; apply normalize_eq_self_of_norm_eq_one
  cases h : F.negative i <;> simp [v]

end Face

end SignedAxis
