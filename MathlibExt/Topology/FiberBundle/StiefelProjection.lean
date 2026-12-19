/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Local triviality of real Stiefel projections

Orthogonal reflections align a finite prefix of a frame with a neighboring prefix. Once
aligned, the remaining vectors form a frame in the fixed orthogonal complement.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.2, Examples 4.53–4.54, printed pp. 381–383.
-/

public noncomputable section
open Set Topology Submodule ContinuousMap
open scoped InnerProductSpace RealInnerProductSpace
namespace Topology.Stiefel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Real Stiefel space of orthonormal frames.** For a real inner product space $E$ and
an index set $J$, take the orthonormal families $(v_j)_{j\in J}$ in $E$, with the
subspace topology of $E^J$. The order of the labels is retained; one does not identify
different frames spanning the same subspace.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.53, pp. 381–382, for finite frames in Euclidean space.
The indexed real inner product space formulation is used here. -/
abbrev Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : Type*) :=
  {v : J → E // Orthonormal ℝ v}

variable {J L : Type*}

/-- **Projection to a retained subframe.** An orthonormal frame in a real inner product
space indexed by $J\sqcup L$ projects continuously to the frame formed by its $J$-entries.
Both spaces use coordinatewise convergence.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.54, p. 383, for the projection retaining the first
$m$ vectors of a finite frame. General index sets are allowed here. -/
def forgetTail : C(Frame E (J ⊕ L), Frame E J) :=
  ⟨fun v ↦ ⟨v.val ∘ Sum.inl, v.2.comp _ Sum.inl_injective⟩, by
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    exact (continuous_apply (Sum.inl i)).comp (continuous_subtype_val (p := Orthonormal ℝ))⟩

@[simp] theorem forgetTail_apply (z : Frame E (J ⊕ L)) (j : J) :
    (forgetTail z).val j = z.val (.inl j) := by rfl

private def turn (a b : E) := (ℝ ∙ a).reflection.trans (ℝ ∙ (a + b)).reflection

private theorem turn_align (a b : E) (h : ‖a‖ = ‖b‖) : turn a b a = b := by
  have H := Submodule.reflection_sub (v := a) (w := -b) (by simpa using h)
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply, neg_inj] at H
  change (ℝ ∙ (a + b)).reflection ((ℝ ∙ a).reflection a) = b
  rw [Submodule.reflection_mem_subspace_eq_self (mem_span_singleton_self a)]; exact H

private theorem turn_self (a : E) : turn a a = LinearIsometryEquiv.refl ℝ E := by
  have sub : ℝ ∙ (a + a) = ℝ ∙ a := by
    rw [← two_smul ℝ a]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) a
  have eq (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
      (e : U = V) : U.reflection = V.reflection := by subst V; rfl
  unfold turn; rw [eq _ _ sub]
  exact Submodule.reflection_trans_reflection _

private theorem turn_fixed {a b x : E} (ha : ⟪a, x⟫_ℝ = 0) (hb : ⟪b, x⟫_ℝ = 0) :
    turn a b x = x := by
  have h : ⟪a + b, x⟫_ℝ = 0 := by simp [inner_add_left, ha, hb]
  change (ℝ ∙ (a + b)).reflection ((ℝ ∙ a).reflection x) = x
  rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ha), map_neg,
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h), neg_neg]

private theorem reflect_contAt {P : Type*} [TopologicalSpace P] {a x : P → E} {z : P}
    (ha : ContinuousAt a z) (hx : ContinuousAt x z) (hn : a z ≠ 0) :
    ContinuousAt (fun w ↦ (ℝ ∙ a w).reflection (x w)) z := by
  simp only [Submodule.reflection_singleton_apply]
  exact (((ha.inner hx).div (ha.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))).smul ha
    |>.const_smul (2 : ℕ)).sub hx

-- The isometries are defined even at antipodal vectors. Only assert continuity where
-- all the bisectors used in the construction are nonzero.
/-- **Locally align a moving finite real frame by ambient linear isometries.** Let a
family of orthonormal $m$-frames in a real inner product space vary continuously in a
parameter. Fix a reference parameter $o$. One can choose ambient orthogonal operators
sending the reference frame to each frame in order, with the identity at $o$. On an open
neighborhood of $o$, application of both the operator and its inverse is jointly
continuous in the parameter and the vector. No continuity is asserted elsewhere.

Source: This normalized alignment is derived here for the local frame charts of
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.54, p. 383; the source treats finite Euclidean spaces. -/
theorem exists_local_alignment {P : Type*} [TopologicalSpace P] (n : ℕ) (v : P → Frame E (Fin n))
    (cv : ∀ i, Continuous (fun w ↦ (v w).val i)) (o : P) :
    ∃ (U : Set P) (T : P → E ≃ₗᵢ[ℝ] E), IsOpen U ∧ o ∈ U ∧ T o = LinearIsometryEquiv.refl ℝ E ∧
      (∀ w i, T w ((v o).val i) = (v w).val i) ∧
      (∀ w ∈ U, ∀ x, ContinuousAt (fun z : P × E ↦ T z.1 z.2) (w, x)) ∧
      ∀ w ∈ U, ∀ x, ContinuousAt (fun z : P × E ↦ (T z.1).symm z.2) (w, x) := by
  induction n with
  | zero => exact ⟨univ, fun _ ↦ .refl ℝ E, isOpen_univ, trivial, rfl, fun _ i ↦ i.elim0,
      fun _ _ _ ↦ continuous_snd.continuousAt, fun _ _ _ ↦ continuous_snd.continuousAt⟩
  | succ n ih =>
    let small (w : P) : Frame E (Fin n) :=
      ⟨(v w).val ∘ Fin.castSucc, (v w).2.comp _ (Fin.castSucc_injective n)⟩
    obtain ⟨U, T, op, ho, atO, pre, cT, cI⟩ := ih small (fun i ↦ cv _)
    let a (w : P) := T w ((v o).val (Fin.last n))
    let b (w : P) := (v w).val (Fin.last n)
    have ca {w} (hw : w ∈ U) : ContinuousAt a w :=
      (cT w hw ((v o).val (Fin.last n))).comp
        (f := fun w : P ↦ (w, (v o).val (Fin.last n)))
      (continuous_id.prodMk (continuous_const (y := (v o).val (Fin.last n)))).continuousAt
    have cb : Continuous b := cv _
    have normA (w : P) : ‖a w‖ = 1 := ((T w).norm_map _).trans ((v o).2.norm_eq_one _)
    have ha (w : P) : a w ≠ 0 := norm_ne_zero_iff.mp (by rw [normA]; norm_num)
    let U' := U ∩ (fun w ↦ a w + b w) ⁻¹' ({0} : Set E)ᶜ
    have op' : IsOpen U' := (show ContinuousOn (fun w ↦ a w + b w) U from fun w hw ↦
      ((ca hw).add cb.continuousAt).continuousWithinAt).isOpen_inter_preimage op
        isClosed_singleton.isOpen_compl
    have ao : a o = b o := by simp [a, b, atO]
    have good : o ∈ U' := ⟨ho, by
      change a o + b o ≠ 0; rw [← ao, ← two_smul ℝ]; exact smul_ne_zero (by norm_num) (ha _)⟩
    let S (w : P) := (T w).trans (turn (a w) (b w))
    refine ⟨U', S, op', good, ?_, ?_, ?_, ?_⟩
    · ext x; simp [S, ao, turn_self, atO]
    · intro w i; induction i using Fin.lastCases with
      | last =>
        change turn (a w) (b w) (a w) = b w
        exact turn_align (a w) (b w) ((normA w).trans ((v w).2.norm_eq_one (Fin.last n)).symm)
      | cast j =>
        have ep : T w ((v o).val j.castSucc) = (v w).val j.castSucc := pre w j
        change turn (a w) (b w) (T w ((v o).val j.castSucc)) = _; rw [ep]
        apply turn_fixed
        · rw [← ep]; change ⟪T w ((v o).val (Fin.last n)), T w ((v o).val j.castSucc)⟫_ℝ = 0
          rw [LinearIsometryEquiv.inner_map_map]
          exact (v o).2.inner_eq_zero (Fin.castSucc_ne_last j).symm
        · exact (v w).2.inner_eq_zero (Fin.castSucc_ne_last j).symm
    · intro w hw x
      have A := (ca hw.1).comp (continuous_fst.continuousAt (x := (w, x)))
      have B := cb.continuousAt.comp (continuous_fst.continuousAt (x := (w, x)))
      exact reflect_contAt (A.add B) (reflect_contAt A (cT w hw.1 x) (ha w)) hw.2
    · intro w hw x
      have A := (ca hw.1).comp (continuous_fst.continuousAt (x := (w, x)))
      have B := cb.continuousAt.comp (continuous_fst.continuousAt (x := (w, x)))
      have H := reflect_contAt A (reflect_contAt (A.add B) continuous_snd.continuousAt hw.2) (ha w)
      let h (z : P × E) := (turn (a z.1) (b z.1)).symm z.2
      exact (cI w hw.1 (h (w, x))).comp (f := fun z : P × E ↦ (z.1, h z))
        (continuous_fst.continuousAt.prodMk H)

private theorem ev (i : J) : Continuous (fun z : Frame E J ↦ z.val i) :=
  (continuous_apply i).comp (continuous_subtype_val (p := Orthonormal ℝ))

-- With pointwise convergence on frames, it is enough to check each vector.
private theorem frameAt {P : Type*} [TopologicalSpace P] {g : P → Frame E J} {z : P}
    (h : ∀ i, ContinuousAt (fun w ↦ (g w).val i) z) : ContinuousAt g z :=
  tendsto_subtype_rng.mpr (continuousAt_pi.mpr h)

local notation "perp(" o ")" => (Submodule.span ℝ (range (Subtype.val o)))ᗮ
local notation "Fiber(" o ", " L ")" => {z : Frame _ (_ ⊕ L) // forgetTail z = o}

private theorem inPerp {o : Frame E J} {x : E} (hx : ∀ j, ⟪o.val j, x⟫_ℝ = 0) : x ∈ perp(o) := by
  have h : span ℝ (range o.val) ≤ (ℝ ∙ x)ᗮ := span_le.mpr (by
    rintro _ ⟨j, rfl⟩; exact mem_orthogonal_singleton_iff_inner_left.mpr (hx j))
  exact (mem_orthogonal _ _).mpr (fun v hv ↦ mem_orthogonal_singleton_iff_inner_left.mp (h hv))

private def tail (o : Frame E J) (z : Fiber(o, L)) : Frame perp(o) L := by
  let u (i : L) : perp(o) := ⟨z.val.val (.inr i), inPerp (fun j ↦ by
    have h : z.val.val (.inl j) = o.val j := congrArg (fun a : Frame E J ↦ a.val j) z.2
    rw [← h]; exact z.val.2.inner_eq_zero (by simp))⟩
  refine ⟨u, ?_⟩
  have h := z.val.2.comp Sum.inr Sum.inr_injective
  exact ((perp(o)).subtypeₗᵢ.orthonormal_comp_iff).mp h

private def extend (o : Frame E J) (t : Frame perp(o) L) : Fiber(o, L) := by
  classical
  let v : J ⊕ L → E := Sum.elim o.val (fun i ↦ (t.val i).val)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; rintro (i | i) (j | j)
    · simpa [v] using (orthonormal_iff_ite.mp o.2 i j)
    · simpa [v] using (inner_right_of_mem_orthogonal (subset_span (mem_range_self i)) (t.val j).2)
    · simpa [v] using (inner_left_of_mem_orthogonal (subset_span (mem_range_self j)) (t.val i).2)
    · simpa [v] using (orthonormal_iff_ite.mp t.2 i j)
  exact ⟨⟨v, hv⟩, Subtype.ext rfl⟩

/-- **The fiber of a real Stiefel projection.** Fix a retained orthonormal family $o$ in
$E$. In the fiber over $o$, the remaining vectors constitute an orthonormal frame in the
orthogonal complement of the span of $o$. Reading the remaining vectors gives a
homeomorphism onto that frame space, with inverse given by adjoining $o$ again.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.54, p. 383, for finite Euclidean frames. Arbitrary
real inner product spaces and index sets are allowed here. -/
def fiberHomeomorph (o : Frame E J) : Fiber(o, L) ≃ₜ Frame perp(o) L where
  toFun := tail o
  invFun := extend o
  left_inv z := by
    apply Subtype.ext; apply Subtype.ext; funext i; cases i with
    | inl j => exact (congrArg (fun a : Frame E J ↦ a.val j) z.2).symm
    | inr j => rfl
  right_inv _ := rfl
  continuous_toFun := continuous_iff_continuousAt.mpr fun z ↦ frameAt fun i ↦
    ((ev (E := E) (Sum.inr (α := J) i)).comp
      (continuous_subtype_val (p := fun z ↦ forgetTail z = o))).continuousAt.codRestrict _
  continuous_invFun := by
    apply Continuous.subtype_mk; apply continuous_iff_continuousAt.mpr; intro z; apply frameAt
    rintro (i | i)
    · exact continuousAt_const
    · exact (continuous_subtype_val.comp (ev i)).continuousAt

theorem fiberHomeomorph_apply (o : Frame E J) (z : Fiber(o, L)) (i : L) :
    (((fiberHomeomorph o z).val i).val : E) = z.val.val (.inr i) := by rfl

private def move (e : E ≃ₗᵢ[ℝ] E) (v : Frame E J) : Frame E J :=
  ⟨e ∘ v.val, v.2.comp_linearIsometryEquiv _⟩

private def fiberChart {m : ℕ} (o : Frame E (Fin m))
    (U : Set (Frame E (Fin m))) (op : IsOpen U) (T : Frame E (Fin m) → E ≃ₗᵢ[ℝ] E)
    (hv : ∀ w i, T w (o.val i) = w.val i)
    (ch : ∀ w ∈ U, ∀ x, ContinuousAt (fun z : Frame E (Fin m) × E ↦ T z.1 z.2) (w, x))
    (ci : ∀ w ∈ U, ∀ x, ContinuousAt (fun z : Frame E (Fin m) × E ↦ (T z.1).symm z.2) (w, x)) :
    Bundle.Trivialization (Fiber(o, L)) (forgetTail (E := E) (J := Fin m) (L := L)) := by
  let f := forgetTail (E := E) (J := Fin m) (L := L)
  let coord (v : Frame E (Fin m ⊕ L)) : Fiber(o, L) := ⟨move (T (f v)).symm v, by
    apply Subtype.ext; funext i
    exact (T (f v)).symm_apply_eq.mpr (hv (f v) i).symm⟩
  let back (z : Frame E (Fin m) × Fiber(o, L)) := move (T z.1) z.2.val
  have proj (z : Frame E (Fin m) × Fiber(o, L)) : f (back z) = z.1 := by
    apply Subtype.ext; funext i; change T z.1 (z.2.val.val (.inl i)) = z.1.val i
    rw [show z.2.val.val (.inl i) = o.val i from
      congrArg (fun w : Frame E (Fin m) ↦ w.val i) z.2.2, hv]
  exact {
    toFun := fun v ↦ (f v, coord v)
    invFun := back
    source := f ⁻¹' U
    target := U ×ˢ univ
    map_source' := fun _ h ↦ ⟨h, trivial⟩
    map_target' := fun z hz ↦ show f (back z) ∈ U by rw [proj]; exact hz.1
    left_inv' := fun v _ ↦ Subtype.ext (funext (fun i ↦ (T (f v)).apply_symm_apply (v.val i)))
    right_inv' := fun z _ ↦ Prod.ext (proj z) (Subtype.ext (Subtype.ext (funext (fun i ↦ by
      change (T (f (back z))).symm (T z.1 (z.2.val.val i)) = z.2.val.val i
      rw [proj, LinearIsometryEquiv.symm_apply_apply]))))
    open_source := op.preimage f.continuous
    open_target := op.prod isOpen_univ
    continuousOn_toFun := fun v hv ↦ (f.continuous.continuousAt.prodMk
      ((tendsto_subtype_rng (f := coord) (x := coord v)).mpr
      (frameAt (g := fun w ↦ move (T (f w)).symm w) (fun i ↦
        (ci _ hv (v.val i)).comp (f := fun w ↦ (f w, w.val i))
          (f.continuous.prodMk (ev i)).continuousAt)))).continuousWithinAt
    continuousOn_invFun := fun z hz ↦ (frameAt (g := back) (fun i ↦
      (ch z.1 hz.1 (z.2.val.val i)).comp
        (f := fun w : Frame E (Fin m) × Fiber(o, L) ↦ (w.1, w.2.val.val i))
        (continuous_fst.prodMk
          ((ev i).comp
            (continuous_subtype_val.comp continuous_snd))).continuousAt)).continuousWithinAt
    baseSet := U
    open_baseSet := op
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ ↦ rfl }

/-- **Local triviality of the real Stiefel projection.** Retain a finite ordered
orthonormal frame and forget the remaining vectors. At each retained frame $o$ there is
an open bundle chart with fiber the space of remaining frames in the orthogonal
complement of its span. The chart projects to the retained frame in its first
coordinate. At $o$ the fiber coordinate is the actual remaining family, not a change of
basis in the complement.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.54, p. 383, for finite real Euclidean frames. The
construction for arbitrary real inner product spaces and arbitrary tail indices is derived here. -/
theorem exists_chart {m : ℕ} (o : Frame E (Fin m)) (L : Type*) :
    ∃ e : Bundle.Trivialization (Frame perp(o) L) (forgetTail (L := L)), o ∈ e.baseSet ∧
      ∀ z : Fiber(o, L), (e z.val).2 = fiberHomeomorph o z := by
  obtain ⟨U, T, op, ho, hid, hv, ch, ci⟩ := exists_local_alignment m id (fun i ↦ ev i) o
  let e := fiberChart (L := L) o U op T hv ch ci
  refine ⟨e.transFiberHomeomorph (fiberHomeomorph o), ho, fun z ↦ ?_⟩
  apply congrArg (fiberHomeomorph o); apply Subtype.ext; apply Subtype.ext; funext i
  change (T (forgetTail z.val)).symm (z.val.val i) = z.val.val i
  rw [z.2, hid]; rfl

private def changeSpace {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (J : Type*) : Frame E J ≃ₜ Frame F J where
  toFun v := ⟨e ∘ v.val, v.2.comp_linearIsometryEquiv e⟩
  invFun v := ⟨e.symm ∘ v.val, v.2.comp_linearIsometryEquiv e.symm⟩
  left_inv v := Subtype.ext (funext fun i ↦ e.symm_apply_apply (v.val i))
  right_inv v := Subtype.ext (funext fun i ↦ e.apply_symm_apply (v.val i))
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ ↦ frameAt fun i ↦
    (e.continuous.comp (ev i)).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ ↦ frameAt fun i ↦
    (e.symm.continuous.comp (ev i)).continuousAt

private theorem perp_dim [FiniteDimensional ℝ E] {m : ℕ} (o : Frame E (Fin m)) :
    Module.finrank ℝ perp(o) = Module.finrank ℝ E - m := by
  have h := (span ℝ (range o.val)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card o.2.linearIndependent, Fintype.card_fin] at h; omega

/-- **Euclidean fiber model for real Stiefel bundles.** In a $k$-dimensional real inner
product space, retaining $m$ entries of an ordered orthonormal frame has local bundle
charts with a single model fiber: the space of the remaining frames in $\mathbb R^{k-m}$.
In particular an $(m+r)$-frame projects to its $m$-frame with fiber $V_r(\mathbb R^{k-m})$.
If no such extension exists the model fiber is empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.54, p. 383, in the real case with $m<m+r\le k$.
Other tail index sets and the empty-fiber convention are derived here. -/
theorem euclidean_chart [FiniteDimensional ℝ E] {m : ℕ} (o : Frame E (Fin m)) (L : Type*) :
    ∃ e : Bundle.Trivialization (Frame (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - m))) L)
      (forgetTail (L := L)), o ∈ e.baseSet := by
  obtain ⟨e, he, _⟩ := exists_chart o L
  let b := (stdOrthonormalBasis ℝ perp(o)).reindex (finCongr (perp_dim o))
  exact ⟨e.transFiberHomeomorph (changeSpace b.repr L), he⟩

/-- **The real Stiefel projection is open.** For any finite retained family, forgetting
the remaining vectors sends open sets of orthonormal frames to open sets of retained
frames. This also applies when the total space is empty.

Source: This open-map consequence is derived here from the real frame bundles of
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.54, p. 383, with arbitrary real inner product space
and tail index set allowed here. -/
theorem isOpenMap_forgetTail (m : ℕ) (L : Type*) :
    IsOpenMap (forgetTail (E := E) (J := Fin m) (L := L)) := by
  apply IsOpenMap.of_nhds_le; intro v
  obtain ⟨e, he, _⟩ := exists_chart (forgetTail v) L
  exact (e.map_proj_nhds (x := v) (e.mem_source.mpr he)).ge

/-- **When a finite orthonormal frame extends.** In a real inner product space of finite
dimension $k$, an $m$-frame extends by $r$ more orthonormal vectors if and only if
$m+r\le k$. This includes $r=0$. The assertion is made over a given $m$-frame, so is
not a claim about surjectivity onto an empty base.

Source: This criterion, including the empty fibers, is derived here from the orthogonal
complement description in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.54, p. 383. -/
theorem mem_range_iff [FiniteDimensional ℝ E] {m : ℕ} (o : Frame E (Fin m)) (r : ℕ) :
    o ∈ range (forgetTail (L := Fin r)) ↔ m + r ≤ Module.finrank ℝ E := by
  constructor
  · rintro ⟨z, _⟩; simpa using z.2.linearIndependent.fintype_card_le_finrank
  · intro h
    have dim := perp_dim o
    let emb := Fin.castLE (show r ≤ Module.finrank ℝ perp(o) by omega)
    let b := stdOrthonormalBasis ℝ perp(o)
    let extra : Frame perp(o) (Fin r) := ⟨b ∘ emb, b.orthonormal.comp _ (Fin.castLE_injective _)⟩
    let z := (fiberHomeomorph o).symm extra
    exact ⟨z.val, z.2⟩

/-- **The Stiefel projection has the quotient topology in the admissible range.** In a
finite-dimensional real inner product space of dimension at least $m+r$, forgetting
$r$ entries of an $(m+r)$-frame gives a surjective quotient map onto the $m$-frames.
The topology on the base is its original subspace topology on families of vectors.

Source: This quotient-map consequence of local triviality and nonempty fibers is derived
here from A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.54, p. 383, for the real Stiefel projection. -/
theorem isQuotientMap_forgetTail [FiniteDimensional ℝ E] {m r : ℕ}
    (h : m + r ≤ Module.finrank ℝ E) :
    IsQuotientMap (forgetTail (E := E) (J := Fin m) (L := Fin r)) :=
  (isOpenMap_forgetTail (E := E) m (Fin r)).isQuotientMap forgetTail.continuous
    (fun o ↦ (mem_range_iff o r).mpr h)

private def splitIndices (m r : ℕ) : Frame E (Fin (m + r)) ≃ₜ Frame E (Fin m ⊕ Fin r) where
  toFun v := ⟨v.val ∘ finSumFinEquiv, v.2.comp _ finSumFinEquiv.injective⟩
  invFun v := ⟨v.val ∘ finSumFinEquiv.symm, v.2.comp _ finSumFinEquiv.symm.injective⟩
  left_inv v := Subtype.ext (funext fun i ↦ congrArg v.val (finSumFinEquiv.apply_symm_apply i))
  right_inv v := Subtype.ext (funext fun i ↦ congrArg v.val (finSumFinEquiv.symm_apply_apply i))
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ ↦ frameAt fun _ ↦ (ev _).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ ↦ frameAt fun _ ↦ (ev _).continuousAt

/-- **Bundle charts for the first columns of an ordered real frame.** Retaining the first
$m$ columns of an ordered $(m+r)$-frame in a $k$-dimensional real inner product space
is locally trivial with model fiber the ordered $r$-frames in $\mathbb R^{k-m}$.
The labels on the retained vectors are their original positions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 4.54, p. 383, for real frames with $m<m+r\le k$.
The empty and zero-column cases are included here. -/
theorem first_columns_chart [FiniteDimensional ℝ E] {m : ℕ} (o : Frame E (Fin m)) (r : ℕ) :
    ∃ e : Bundle.Trivialization (Frame (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - m))) (Fin r))
      (fun z : Frame E (Fin (m + r)) ↦
        (⟨z.val ∘ Fin.castAdd r, z.2.comp _ (Fin.castAdd_injective _ _)⟩ : Frame E (Fin m))),
      o ∈ e.baseSet := by
  obtain ⟨e, he⟩ := euclidean_chart o (Fin r)
  exact ⟨e.compHomeomorph (splitIndices m r), he⟩

private abbrev Line := EuclideanSpace ℝ (Fin 1)
private def e₀ : Line := EuclideanSpace.single 0 1
private lemma e₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one 0
private lemma sign_cases (v : Frame Line (Fin 1)) : v.val 0 0 = 1 ∨ v.val 0 0 = -1 := by
  have h := v.2.norm_eq_one 0
  have w : v.val 0 = (v.val 0 0) • e₀ := by ext i; fin_cases i; simp [e₀]
  rw [w, norm_smul, e₀_norm, mul_one, Real.norm_eq_abs] at h
  exact (abs_eq zero_le_one).mp h

-- In one real dimension the two possible frames are distinguished by a coordinate sign.
private def signs : Frame Line (Fin 1) ≃ₜ Bool := by
  let s (v : Frame Line (Fin 1)) := decide (0 < v.val 0 0)
  let vec (b : Bool) : Frame Line (Fin 1) := ⟨fun _ ↦ if b then e₀ else -e₀,
    orthonormal_subsingleton_iff.mpr (fun _ ↦ by cases b <;> simp [e₀_norm])⟩
  refine { toFun := s, invFun := vec, left_inv := ?_, right_inv := ?_, continuous_toFun := ?_,
           continuous_invFun := continuous_of_discreteTopology }
  · intro v; apply Subtype.ext; funext j; fin_cases j; ext i; fin_cases i
    rcases sign_cases v with h | h <;> norm_num [s, vec, e₀, h]
  · intro b; cases b <;> norm_num [s, vec, e₀]
  · change Continuous (fun v : Frame Line (Fin 1) ↦ decide (0 < v.val 0 0))
    have c := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (ev (E := Line) (J := Fin 1) 0)
    have cf : Continuous (fun v : Frame Line (Fin 1) ↦ if v.val 0 0 ≤ 0 then false else true) :=
      Continuous.if_le continuous_const continuous_const c continuous_const (fun v h ↦ by
        change v.val 0 0 = 0 at h; rcases sign_cases v with h'|h' <;> exfalso <;> linarith)
    apply cf.congr; intro v; by_cases h : v.val 0 0 ≤ 0 <;> simp [h, lt_of_not_ge, not_lt_of_ge]

/-- **Completing an orthonormal frame in real codimension one is a two-sheeted cover.**
In dimension $m+1$, the projection forgetting the final vector of a full orthonormal
frame is a covering map. Near each retained $m$-frame there is a covering chart with a
two-point discrete fiber, corresponding to the two choices of a final unit normal.
No orientation of the ambient space is required.

Source: This is the codimension-one real case of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Example 4.54, p. 383; the explicit two-sheet covering formulation is derived here. -/
theorem double_cover [FiniteDimensional ℝ E] {m : ℕ} (h : Module.finrank ℝ E = m + 1) :
    let p := forgetTail (E := E) (J := Fin m) (L := Fin 1)
    IsCoveringMap p ∧ ∀ o, ∃ e : Bundle.Trivialization Bool p, o ∈ e.baseSet := by
  intro p
  have charts (o : Frame E (Fin m)) : ∃ e : Bundle.Trivialization Bool p, o ∈ e.baseSet := by
    obtain ⟨e, he⟩ := euclidean_chart o (Fin 1)
    have d : Module.finrank ℝ E - m = 1 := by omega
    let c : Frame (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - m))) (Fin 1) ≃ₜ Bool := by
      rw [d]; exact signs
    exact ⟨e.transFiberHomeomorph c, he⟩
  exact ⟨IsFiberBundle.isCoveringMap charts, charts⟩

end Topology.Stiefel
