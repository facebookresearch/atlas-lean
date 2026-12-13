/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
public import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-! # Forgetting points in ordered planar configurations

The first labels are retained and the remaining points may move anywhere in their complement.
Local ambient changes of coordinates move the retained points while giving simultaneous charts
for any number of additional points.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §4.2, pp. 376–377 (definition of a local bundle trivialization) and §4.K,
  Example 4K.4, p. 481 (unordered point coordinates). The configuration bundle is derived here.
-/

public section

noncomputable section

open Function Set Metric Topology Finset

namespace ConfigurationProjection

variable {n k : ℕ}

abbrev Conf (n : ℕ) (X : Type*) := {u : Fin n → X // Injective u}

private abbrev coordinate (i : Fin n) : C(Conf n ℂ, ℂ) :=
  ⟨fun u ↦ u.val i, (continuous_apply i).comp continuous_subtype_val⟩

abbrev puncturedPlane (u : Conf n ℂ) := (range u.val)ᶜ

def forget (n k : ℕ) : C(Conf (n + k) ℂ, Conf n ℂ) where
  toFun a := ⟨a.val ∘ Fin.castAdd k, a.property.comp (Fin.castAdd_injective n k)⟩
  continuous_toFun := (continuous_pi fun i ↦ (coordinate (Fin.castAdd k i)).continuous).subtype_mk _

lemma forget_apply (a : Conf (n + k) ℂ) (i : Fin n) :
    (forget n k a).val i = a.val (Fin.castAdd k i) := by rfl

private lemma sep_exists (u : Conf n ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 2 * r ≤ dist (u.val i) (u.val j) := by
  classical
  let S : Finset ℝ := {1} ∪ univ.image (fun p : Fin n × Fin n ↦
    if p.1 = p.2 then 1 else dist (u.val p.1) (u.val p.2))
  have hn : S.Nonempty := ⟨1, by simp [S]⟩
  have hp : ∀ t ∈ S, 0 < t := by
    intro t ht
    dsimp only [S] at ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain rfl := Finset.mem_singleton.mp ht; norm_num
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp ht
      split_ifs with e
      · norm_num
      · exact dist_pos.mpr (u.property.ne e)
  refine ⟨S.min' hn / 2, by exact div_pos (hp _ (S.min'_mem hn)) (by norm_num), ?_⟩
  intro i j hij
  have h : dist (u.val i) (u.val j) ∈ S := Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨(i, j), mem_univ _, by simp [hij]⟩
  have := S.min'_le _ h; linarith

def diskRadius (u : Conf n ℂ) : ℝ := (sep_exists u).choose
lemma diskRadius_pos (u : Conf n ℂ) : 0 < diskRadius u := (sep_exists u).choose_spec.1
private lemma separated (u : Conf n ℂ) (i j : Fin n) (h : i ≠ j) :
    2 * diskRadius u ≤ dist (u.val i) (u.val j) := (sep_exists u).choose_spec.2 i j h

def chartDomain (u : Conf n ℂ) : Set (Conf n ℂ) :=
  {v | ∀ i, dist (v.val i) (u.val i) < diskRadius u / (2 * ((n : ℝ) + 1))}

lemma mem_chartDomain_iff (u v : Conf n ℂ) : v ∈ chartDomain u ↔
    ∀ i, dist (v.val i) (u.val i) < diskRadius u / (2 * ((n : ℝ) + 1)) := by rfl

lemma chartDomain_open (u : Conf n ℂ) : IsOpen (chartDomain u) := by
  have e : chartDomain u =
      ⋂ i, {v | dist (v.val i) (u.val i) < diskRadius u / (2 * ((n : ℝ) + 1))} := by
    ext; simp [chartDomain]
  rw [e]; apply isOpen_iInter_of_finite; intro i
  exact isOpen_lt ((coordinate i).continuous.dist continuous_const) continuous_const

lemma mem_chartDomain (u : Conf n ℂ) : u ∈ chartDomain u := by
  intro i; rw [dist_self]; exact div_pos (diskRadius_pos u) (by positivity)

private def weight (u : Conf n ℂ) (i : Fin n) (z : ℂ) :=
  max (1 - dist z (u.val i) / diskRadius u) 0

private lemma weight_at (u : Conf n ℂ) (i j : Fin n) :
    weight u i (u.val j) = if i = j then 1 else 0 := by
  split_ifs with e
  · subst j; simp [weight]
  · have h := separated u j i (Ne.symm e); have hr := diskRadius_pos u
    apply max_eq_right; have : 1 ≤ dist (u.val j) (u.val i) / diskRadius u := by
      apply (le_div_iff₀ hr).mpr; linarith
    linarith

private lemma weight_cont (u : Conf n ℂ) (i : Fin n) : Continuous (weight u i) := by
  unfold weight; fun_prop

private lemma weight_bound (u : Conf n ℂ) (i : Fin n) (z w : ℂ) :
    |weight u i z - weight u i w| ≤ dist z w / diskRadius u := by
  have hr := diskRadius_pos u
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  rw [show 1 - dist z (u.val i) / diskRadius u - (1 - dist w (u.val i) / diskRadius u) =
    (dist w (u.val i) - dist z (u.val i)) / diskRadius u by ring, abs_div, abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  simpa [Real.dist_eq, dist_comm w z] using dist_dist_dist_le_left w z (u.val i)

private def shift (u v : Conf n ℂ) (z : ℂ) : ℂ :=
  ∑ i, weight u i z • (v.val i - u.val i)

private lemma shift_cont (u : Conf n ℂ) : Continuous (fun x : Conf n ℂ × ℂ ↦ shift u x.1 x.2) := by
  unfold shift; apply continuous_finsetSum; intro i _
  exact ((weight_cont u i).comp continuous_snd).smul
    (((coordinate i).continuous.comp continuous_fst).sub continuous_const)

private lemma shift_at (u v : Conf n ℂ) (i : Fin n) : shift u v (u.val i) = v.val i - u.val i := by
  classical
  simp [shift, weight_at, ite_smul]

private lemma shift_bound (u : Conf n ℂ) (v : chartDomain u) (z w : ℂ) :
    dist (shift u v.val z) (shift u v.val w) ≤ (1 / 2 : ℝ) * dist z w := by
  rw [dist_eq_norm, shift, shift, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, dist z w / (2 * ((n : ℝ) + 1)) := by
      apply Finset.sum_le_sum; intro i _
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hv := (v.property i).le
      rw [dist_eq_norm] at hv
      have h := mul_le_mul (weight_bound u i z w) hv (norm_nonneg _)
        (div_nonneg dist_nonneg (diskRadius_pos u).le)
      exact h.trans_eq (by field_simp [ne_of_gt (diskRadius_pos u)])
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h : 0 < 2 * ((n : ℝ) + 1) := by positivity
      rw [← mul_div_assoc, div_le_iff₀ h]
      nlinarith [show 0 ≤ dist z w from dist_nonneg]

private def backFn (u : Conf n ℂ) (v : chartDomain u) (b z : ℂ) := b - shift u v.val z
private lemma contraction (u : Conf n ℂ) (v : chartDomain u) (b : ℂ) :
    ContractingWith (1 / 2 : NNReal) (backFn u v b) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun z w ↦ ?_⟩
  simpa [backFn, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using shift_bound u v z w

private def inverse (u : Conf n ℂ) (v : chartDomain u) (b : ℂ) :=
  (contraction u v b).fixedPoint (backFn u v b)

private lemma inverse_eq (u : Conf n ℂ) (v : chartDomain u) (b : ℂ) :
    backFn u v b (inverse u v b) = inverse u v b := (contraction u v b).fixedPoint_isFixedPt

private lemma fix_cont {X : Type*} [TopologicalSpace X] (f : X → ℂ → ℂ)
    (h : ∀ x, ContractingWith (1 / 2 : NNReal) (f x)) (hc : ∀ z, Continuous (fun x ↦ f x z)) :
    Continuous (fun x ↦ (h x).fixedPoint (f x)) := by
  rw [continuous_iff_continuousAt]; intro a
  let z := (h a).fixedPoint (f a)
  change Filter.Tendsto (fun x ↦ (h x).fixedPoint (f x)) (𝓝 a) (𝓝 z)
  rw [tendsto_iff_dist_tendsto_zero]
  let D (x : X) := dist z (f x z) / (1 - ((1 / 2 : NNReal) : ℝ))
  have bound (x : X) : dist ((h x).fixedPoint (f x)) z ≤ D x := by
    rw [dist_comm]; exact (h x).dist_fixedPoint_le z
  have cd : Continuous D := (continuous_const.dist (hc z)).div_const _
  have e : D a = 0 := by
    change dist z (f a z) / _ = 0
    rw [show f a z = z from (h a).fixedPoint_isFixedPt, dist_self, zero_div]
  have lim : Filter.Tendsto D (𝓝 a) (𝓝 0) := e ▸ cd.continuousAt (x := a)
  exact squeeze_zero (fun _ ↦ dist_nonneg) bound lim

private lemma back_cont (u : Conf n ℂ) (z : ℂ) :
    Continuous (fun x : chartDomain u × ℂ ↦ backFn u x.1 x.2 z) := by
  have cv : Continuous (fun x : chartDomain u × ℂ ↦ (x.1.val, z)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_const
  have cs := (shift_cont u).comp cv
  have hb := (continuous_snd (X := (chartDomain u : Type _)) (Y := ℂ)).sub cs
  exact hb

private lemma inv_cont (u : Conf n ℂ) :
    Continuous (fun x : chartDomain u × ℂ ↦ inverse u x.1 x.2) := by
  unfold inverse
  exact fix_cont (X := chartDomain u × ℂ) (fun x ↦ backFn u x.1 x.2) (fun x ↦ contraction u x.1 x.2)
    (back_cont u)

/-! ## Ambient motion of the punctures -/

def ambientMove (u : Conf n ℂ) (v : chartDomain u) : ℂ ≃ₜ ℂ where
  toFun z := z + shift u v.val z
  invFun := inverse u v
  left_inv z := by
    apply Eq.symm; apply (contraction u v _).fixedPoint_unique
    change z + shift u v.val z - shift u v.val z = z; abel
  right_inv z := by
    have e := inverse_eq u v z
    change z - shift u v.val (inverse u v z) = inverse u v z at e
    change inverse u v z + shift u v.val (inverse u v z) = z; linear_combination -e
  continuous_toFun := by
    have h : Continuous (fun z : ℂ ↦ (v.val, z)) := continuous_const.prodMk continuous_id
    have cs := (shift_cont u).comp h; exact continuous_id.add cs
  continuous_invFun := by
    have h : Continuous (fun z : ℂ ↦ (v, z)) := continuous_const.prodMk continuous_id
    exact (inv_cont u).comp h

lemma move_forward (u : Conf n ℂ) :
    Continuous (fun x : chartDomain u × ℂ ↦ ambientMove u x.1 x.2) := by
  have cv : Continuous (fun x : chartDomain u × ℂ ↦ (x.1.val, x.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have cs := (shift_cont u).comp cv
  exact continuous_snd.add cs

lemma move_backward (u : Conf n ℂ) :
    Continuous (fun x : chartDomain u × ℂ ↦ (ambientMove u x.1).symm x.2) := inv_cont u

lemma move_mark (u : Conf n ℂ) (v : chartDomain u) (i : Fin n) :
    ambientMove u v (u.val i) = v.val.val i := by
  change u.val i + shift u v.val (u.val i) = _; rw [shift_at]; abel

lemma move_outside (u : Conf n ℂ) (v : chartDomain u) (z : ℂ)
    (h : ∀ i, diskRadius u ≤ dist z (u.val i)) : ambientMove u v z = z := by
  change z + shift u v.val z = z
  have hw (i : Fin n) : weight u i z = 0 := by
    apply max_eq_right
    have := (le_div_iff₀ (diskRadius_pos u)).mpr
      (show 1 * diskRadius u ≤ dist z (u.val i) by simpa using h i)
    linarith
  simp [shift, hw]

lemma move_center (u : Conf n ℂ) (z : ℂ) : ambientMove u ⟨u, mem_chartDomain u⟩ z = z := by
  change z + shift u u z = z; simp [shift]

lemma disks_disjoint (u : Conf n ℂ) (i j : Fin n) (h : i ≠ j) :
    Disjoint (ball (u.val i) (diskRadius u)) (ball (u.val j) (diskRadius u)) := by
  exact Metric.ball_disjoint_ball (by simpa [two_mul] using separated u i j h)

/-- **Nearby ordered planar points move by homeomorphisms supported in disjoint disks.**

Around any ordered tuple of distinct complex numbers, there are disjoint open disks of a
common positive radius and an open neighborhood of the tuple with the following property. For
each nearby tuple there is a homeomorphism of the plane taking each original point to the
corresponding nearby point and fixing everything outside the disks. At the original tuple the
homeomorphism is the identity. Both evaluation of these homeomorphisms and evaluation of their
inverses are jointly continuous in the tuple and the point of the plane.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §4.2, pp. 376–377 (definition of local triviality), and §4.K,
Example 4K.4, p. 481 (unordered point coordinates), as background. The assertion for ordered
planar configurations is derived here. -/
theorem motion (u : Conf n ℂ) : ∃ r : ℝ, 0 < r ∧
    (∀ i j : Fin n, i ≠ j → Disjoint (ball (u.val i) r) (ball (u.val j) r)) ∧
    ∃ U : Set (Conf n ℂ), IsOpen U ∧ ∃ hu : u ∈ U, ∃ H : U → (ℂ ≃ₜ ℂ),
      Continuous (fun z : U × ℂ ↦ H z.1 z.2) ∧ Continuous (fun z : U × ℂ ↦ (H z.1).symm z.2) ∧
      (∀ z, H ⟨u, hu⟩ z = z) ∧ (∀ v : U, ∀ i, H v (u.val i) = v.val.val i) ∧
      ∀ (v : U) (z : ℂ), (∀ i, r ≤ dist z (u.val i)) → H v z = z :=
  ⟨diskRadius u, diskRadius_pos u, disks_disjoint u, chartDomain u, chartDomain_open u,
    mem_chartDomain u, ambientMove u, move_forward u, move_backward u, move_center u, move_mark u,
    move_outside u⟩

/-! ## Reassembling the two groups of labels -/

private def join (u : Conf n ℂ) (b : Conf k (puncturedPlane u)) : Conf (n + k) ℂ :=
  ⟨Fin.append u.val (fun j ↦ (b.val j).val), Fin.append_injective_iff.mpr
    ⟨u.property, Subtype.val_injective.comp b.property, fun i j e ↦ (b.val j).property ⟨i, e⟩⟩⟩

private lemma join_base (u : Conf n ℂ) (b : Conf k (puncturedPlane u)) :
    forget n k (join u b) = u :=
  Subtype.ext <| funext fun i ↦ Fin.append_left u.val (fun j ↦ (b.val j).val) i

private def tailPoint (a : Conf (n + k) ℂ) (j : Fin k) : puncturedPlane (forget n k a) :=
  ⟨a.val (Fin.natAdd n j), by
    rintro ⟨i, e⟩
    have eq := a.property (show a.val (Fin.castAdd k i) = a.val (Fin.natAdd n j) from e)
    have := congrArg Fin.val eq; simp at this; omega⟩

private def transport {u v : Conf n ℂ} (h : ℂ ≃ₜ ℂ) (hm : ∀ i, h (u.val i) = v.val i) :
    puncturedPlane u ≃ₜ puncturedPlane v where
  toFun z := ⟨h z.val, fun ⟨i, e⟩ ↦ z.property ⟨i, h.injective ((hm i).trans e)⟩⟩
  invFun z := ⟨h.symm z.val, fun ⟨i, e⟩ ↦ z.property
    ⟨i, (hm i).symm.trans ((congrArg h e).trans (h.apply_symm_apply z.val))⟩⟩
  left_inv z := Subtype.ext (h.symm_apply_apply z.val)
  right_inv z := Subtype.ext (h.apply_symm_apply z.val)
  continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma tail_inj (a : Conf (n + k) ℂ) : Injective (tailPoint a) := by
  intro i j e; apply Fin.natAdd_injective k n; apply a.property; exact congrArg Subtype.val e

private def mapTuple {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) :
    Conf k A ≃ₜ Conf k B where
  toFun x := ⟨h ∘ x.val, h.injective.comp x.property⟩
  invFun y := ⟨h.symm ∘ y.val, h.symm.injective.comp y.property⟩
  left_inv x := Subtype.ext (funext fun j ↦ h.symm_apply_apply (x.val j))
  right_inv y := Subtype.ext (funext fun j ↦ h.apply_symm_apply (y.val j))
  continuous_toFun := (continuous_pi fun i ↦ h.continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_pi fun i ↦ h.symm.continuous.comp
    ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _

section Chart
variable {u : Conf n ℂ} {U : Set (Conf n ℂ)}
variable (H : U → (ℂ ≃ₜ ℂ)) (hm : ∀ v : U, ∀ i, H v (u.val i) = v.val.val i)

private def pack (x : U × Conf k (puncturedPlane u)) : (forget n k) ⁻¹' U := by
  let b := mapTuple (transport (H x.1) (hm x.1)) x.2
  exact ⟨join x.1.val b, by change forget n k (join _ _) ∈ U; rw [join_base]; exact x.1.property⟩

private abbrev inputBase (a : (forget n k) ⁻¹' U) : U := ⟨forget n k a.val, a.property⟩

private def unpack (a : (forget n k) ⁻¹' U) : U × Conf k (puncturedPlane u) :=
  let v := inputBase a
  (v, (mapTuple (transport (H v) (hm v))).symm ⟨tailPoint a.val, tail_inj a.val⟩)

private lemma unpack_base (a : (forget n k) ⁻¹' U) : (unpack H hm a).1 = inputBase a := rfl

private lemma pack_front (x : U × Conf k (puncturedPlane u)) (i : Fin n) :
    (pack H hm x).val.val (Fin.castAdd k i) = x.1.val.val i :=
  Fin.append_left x.1.val.val (fun j ↦ H x.1 (x.2.val j).val) i

private lemma pack_back (x : U × Conf k (puncturedPlane u)) (j : Fin k) :
    (pack H hm x).val.val (Fin.natAdd n j) = H x.1 (x.2.val j).val :=
  Fin.append_right x.1.val.val (fun j ↦ H x.1 (x.2.val j).val) j

private lemma unpack_back (a : (forget n k) ⁻¹' U) (j : Fin k) :
    ((unpack H hm a).2.val j).val = (H (inputBase a)).symm (a.val.val (Fin.natAdd n j)) := rfl

private lemma pack_unpack (a : (forget n k) ⁻¹' U) : pack H hm (unpack H hm a) = a := by
  apply Subtype.ext; apply Subtype.ext; funext i; induction i using Fin.addCases with
  | left i => exact pack_front ..
  | right j => rw [pack_back, unpack_back, unpack_base, Homeomorph.apply_symm_apply]

private lemma unpack_pack (x : U × Conf k (puncturedPlane u)) : unpack H hm (pack H hm x) = x := by
  have h : inputBase (pack H hm x) = x.1 := Subtype.ext (join_base ..)
  refine Prod.ext h (Subtype.ext (funext fun i ↦ Subtype.ext ?_))
  rw [unpack_back, pack_back, h, Homeomorph.symm_apply_apply]

private lemma input_cont : Continuous (inputBase (U := U) (k := k)) :=
  ((forget n k).continuous.comp continuous_subtype_val).subtype_mk _

private lemma pack_cont (hc : Continuous (fun z : U × ℂ ↦ H z.1 z.2)) :
    Continuous (pack (k := k) H hm) := by
  apply Continuous.subtype_mk; apply Continuous.subtype_mk; apply continuous_pi; intro i
  induction i using Fin.addCases with
  | left i =>
    exact (((coordinate i).continuous.comp continuous_subtype_val).comp continuous_fst).congr
      fun z ↦ (pack_front H hm z i).symm
  | right j =>
    have cb : Continuous (fun z : U × Conf k (puncturedPlane u) ↦ (z.2.val j).val) :=
      continuous_subtype_val.comp (((continuous_apply j).comp continuous_subtype_val).comp
        continuous_snd)
    exact (hc.comp (continuous_fst.prodMk cb)).congr fun z ↦ (pack_back H hm z j).symm

private lemma unpack_cont (hc : Continuous (fun z : U × ℂ ↦ (H z.1).symm z.2)) :
    Continuous (unpack (k := k) H hm) := by
  apply Continuous.prodMk input_cont
  apply Continuous.subtype_mk; apply continuous_pi; intro j; apply Continuous.subtype_mk
  have cb := (coordinate (Fin.natAdd n j)).continuous.comp
    (continuous_subtype_val (p := fun a : Conf (n + k) ℂ ↦ forget n k a ∈ U))
  exact hc.comp (input_cont.prodMk cb)

private def chart (hf : Continuous (fun z : U × ℂ ↦ H z.1 z.2))
    (hb : Continuous (fun z : U × ℂ ↦ (H z.1).symm z.2)) :
    (forget n k) ⁻¹' U ≃ₜ U × Conf k (puncturedPlane u) where
  toFun := unpack H hm
  invFun := pack H hm
  left_inv := pack_unpack H hm
  right_inv := unpack_pack H hm
  continuous_toFun := unpack_cont H hm hb
  continuous_invFun := pack_cont H hm hf

end Chart

/-! ## Local coordinates and a global section -/

/-- **The forgotten planar points have simultaneous local punctured-plane coordinates.**

Fix an ordered tuple $u$ of $n$ distinct points of the complex plane. On a neighborhood $U$ of
$u$, forgetting the last $k$ labels in a configuration of $n+k$ distinct points identifies the
whole inverse image of $U$, homeomorphically over $U$, with $U$ times the ordered
configuration space of $k$ points in the plane punctured at $u$. The neighborhood and the
ambient changes of coordinates for the punctures are independent of $k$. Each of the $k$
remaining positions has its own label; none is quotiented by permutations.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §4.2, pp. 376–377 (definition of local triviality), and §4.K,
Example 4K.4, p. 481 (unordered point coordinates), as background. The assertion for ordered
planar configurations is derived here. -/
def localChart (k : ℕ) (u : Conf n ℂ) :
    (forget n k) ⁻¹' chartDomain u ≃ₜ chartDomain u × Conf k (puncturedPlane u) :=
  chart (ambientMove u) (move_mark u) (move_forward u) (inv_cont u)

lemma chart_fst (u : Conf n ℂ) (a : (forget n k) ⁻¹' chartDomain u) :
    ((localChart k u a).1).val = forget n k a.val := by rfl

lemma chart_mark (u : Conf n ℂ) (a : (forget n k) ⁻¹' chartDomain u) (j : Fin k) :
    ((localChart k u a).2.val j).val = (ambientMove u ⟨_, a.property⟩).symm
      (a.val.val (Fin.natAdd n j)) := by rfl

lemma unchart_mark (u : Conf n ℂ) (v : chartDomain u) (a : Conf k (puncturedPlane u)) (j : Fin k) :
    ((localChart k u).symm (v, a)).val.val (Fin.natAdd n j) = ambientMove u v (a.val j).val :=
  pack_back (ambientMove u) (move_mark u) (v, a) j

lemma local_trivial (k : ℕ) (u : Conf n ℂ) :
    IsHomeomorphicTrivialFiberBundle (Conf k (puncturedPlane u))
      ((chartDomain u).restrictPreimage (forget n k)) := ⟨localChart k u, fun _ ↦ rfl⟩

private def bound (u : Conf n ℂ) : ℝ := ∑ i, ‖u.val i‖
private lemma le_bound (u : Conf n ℂ) (i : Fin n) : ‖u.val i‖ ≤ bound u :=
  Finset.single_le_sum (f := fun j ↦ ‖u.val j‖) (fun _ _ ↦ norm_nonneg _) (mem_univ i)
private lemma bound_cont : Continuous (bound (n := n)) :=
  continuous_finsetSum _ (fun i _ ↦ (coordinate i).continuous.norm)

private def far (u : Conf n ℂ) (j : Fin k) : ℂ := ((bound u + 1 + (j.val : ℝ) : ℝ) : ℂ)
private lemma far_avoids (u : Conf n ℂ) (j : Fin k) (i : Fin n) : u.val i ≠ far u j := by
  intro h; have e := congrArg Complex.re h; change (u.val i).re = bound u + 1 + (j.val : ℝ) at e
  have := le_bound u i; have := Complex.re_le_norm (u.val i)
  have : (0 : ℝ) ≤ j.val := by positivity
  linarith
private def freeSlots (u : Conf n ℂ) (k : ℕ) : Conf k (puncturedPlane u) where
  val j := ⟨far u j, fun ⟨i, e⟩ ↦ far_avoids u j i e⟩
  property := by
    intro i j h; have eq := congrArg (fun z : puncturedPlane u ↦ z.val.re) h
    change bound u + 1 + (i.val : ℝ) = bound u + 1 + (j.val : ℝ) at eq
    apply Fin.ext; exact_mod_cast (add_left_cancel eq)

def extend (n k : ℕ) : C(Conf n ℂ, Conf (n + k) ℂ) where
  toFun u := join u (freeSlots u k)
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    induction i using Fin.addCases with
    | left i => exact (coordinate i).continuous.congr fun u ↦ (Fin.append_left ..).symm
    | right j =>
      have hc : Continuous (fun u : Conf n ℂ ↦ far u j) :=
        Complex.continuous_ofReal.comp ((bound_cont.add continuous_const).add continuous_const)
      exact hc.congr fun u ↦ (Fin.append_right ..).symm

/-- **Forgetting planar configuration points has a continuous section.**

In an ordered configuration of $n$ distinct complex points $u_i$, put $R=1+\sum_i |u_i|$.
Appending the $k$ real points $R,R+1,\ldots,R+k-1$ defines a continuous section of the map
which forgets the last $k$ points. Forgetting them returns the original tuple exactly. This
includes the empty retained tuple and the case when no point is appended.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §4.2, pp. 376–377 (definition of local triviality), and §4.K,
Example 4K.4, p. 481 (unordered point coordinates), as background. The assertion for ordered
planar configurations is derived here. -/
lemma forget_extend (n k : ℕ) (u : Conf n ℂ) : forget n k (extend n k u) = u :=
  join_base u (freeSlots u k)

lemma extend_last (u : Conf n ℂ) (j : Fin k) : (extend n k u).val (Fin.natAdd n j) =
    (((∑ i, ‖u.val i‖) + 1 + (j.val : ℝ) : ℝ) : ℂ) := by
  exact Fin.append_right u.val (fun l ↦ far u l) j

/-- **Forgetting planar configuration points is split surjective on fundamental groups.**

Let $p$ forget the last $k$ labels of an ordered configuration of $n+k$ distinct complex
points and let $s$ append $k$ points on the positive real ray beyond the norms of the retained
points. For any retained tuple $u$, base the larger space at $s(u)$. The composite $p_*s_*$ on
the fundamental group at $u$ is the identity. This asserts a splitting at the specified
basepoints, not a presentation of the configuration fundamental groups.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §4.2, pp. 376–377 (definition of local triviality), and §4.K,
Example 4K.4, p. 481 (unordered point coordinates), as background. The assertion for ordered
planar configurations is derived here. -/
lemma pi_one_split (k : ℕ) (u : Conf n ℂ) :
    (FundamentalGroup.mapOfEq (forget n k) (x := extend n k u) (forget_extend n k u)).comp
      (FundamentalGroup.mapOfEq (extend n k) (x := u) rfl) = MonoidHom.id _ := by
  rw [← FundamentalGroup.mapOfEq_comp (extend n k) (forget n k) rfl (forget_extend n k u)
    (forget_extend n k u)]
  have e : (forget n k).comp (extend n k) = ContinuousMap.id _ :=
    ContinuousMap.ext (forget_extend n k)
  exact (FundamentalGroup.mapOfEq_congr e _ _).trans (FundamentalGroup.mapOfEq_id u rfl)

/-! ## A single chart when the two retained points fix an affine coordinate -/

private def pair : Conf 2 ℂ := ⟨![0, 1], by
  intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *⟩
private lemma distinct_pair (v : Conf 2 ℂ) : v.val 1 - v.val 0 ≠ 0 :=
  sub_ne_zero.mpr (v.property.ne (by decide : (1 : Fin 2) ≠ 0))
private def affMap (v : Conf 2 ℂ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ _ (distinct_pair v)).trans (Homeomorph.addLeft (v.val 0))

private lemma aff_back (v : Conf 2 ℂ) (z : ℂ) :
    (affMap v).symm z = (z - v.val 0) / (v.val 1 - v.val 0) := by
  apply (affMap v).injective; rw [Homeomorph.apply_symm_apply]
  change z = v.val 0 + (v.val 1 - v.val 0) * ((z - v.val 0) / (v.val 1 - v.val 0))
  field_simp [distinct_pair]; ring

private abbrev PairDomain : Type := ↥(univ : Set (Conf 2 ℂ))

private lemma aff_mark (v : PairDomain) (i : Fin 2) :
    affMap v.val (pair.val i) = v.val.val i := by
  fin_cases i <;> simp [pair, affMap]
private lemma aff_cont : Continuous (fun z : PairDomain × ℂ ↦ affMap z.1.val z.2) := by
  change Continuous (fun z : PairDomain × ℂ ↦ (coordinate 0) z.1.val +
    ((coordinate 1) z.1.val - (coordinate 0) z.1.val) * z.2); fun_prop
private lemma aff_inv : Continuous (fun z : PairDomain × ℂ ↦ (affMap z.1.val).symm z.2) := by
  simp only [aff_back]
  change Continuous (fun z : PairDomain × ℂ ↦ (z.2 - (coordinate 0) z.1.val) /
    ((coordinate 1) z.1.val - (coordinate 0) z.1.val))
  apply Continuous.div <;> first | fun_prop | exact fun _ ↦ distinct_pair _

local notation "TwoPunctures" => {z : ℂ // z ≠ 0 ∧ z ≠ 1}
private def pairPlane : puncturedPlane pair ≃ₜ ({z : ℂ | z ≠ 0 ∧ z ≠ 1} : Set ℂ) :=
  Homeomorph.setCongr (by ext z; simp [puncturedPlane, pair, and_comm])

/-- **Keeping two ordered planar points gives a global twice-punctured-plane chart.**

A configuration with two retained ordered points $a,b$ and $k$ additional labeled points is
homeomorphic, over the entire space of retained pairs, to the product of that base and the
space of ordered $k$-point configurations in the plane minus zero and one. Each extra position
$z$ has coordinate $(z-a)/(b-a)$, and a coordinate $w$ returns to the position $a+(b-a)w$. The
two retained points are distinct, so no choice of argument or square root is involved.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §4.2, pp. 376–377 (definition of local triviality), and §4.K,
Example 4K.4, p. 481 (unordered point coordinates), as background. The assertion for ordered
planar configurations is derived here. -/
def pairChart (k : ℕ) : Conf (2 + k) ℂ ≃ₜ Conf 2 ℂ × Conf k TwoPunctures :=
  (Homeomorph.Set.univ _).symm.trans <|
    (chart (fun v ↦ affMap v.val) aff_mark aff_cont aff_inv).trans
      ((Homeomorph.Set.univ _).prodCongr (mapTuple pairPlane))

lemma pair_front (u : Conf (2 + k) ℂ) : (pairChart k u).1 = forget 2 k u := by rfl
lemma pair_shape (u : Conf (2 + k) ℂ) (j : Fin k) :
    ((pairChart k u).2.val j).val = (u.val (Fin.natAdd 2 j) - (forget 2 k u).val 0) /
      ((forget 2 k u).val 1 - (forget 2 k u).val 0) := by
  exact aff_back (forget 2 k u) _

lemma pair_unnormalize (v : Conf 2 ℂ) (b : Conf k TwoPunctures) (j : Fin k) :
    ((pairChart k).symm (v, b)).val (Fin.natAdd 2 j) =
      v.val 0 + (v.val 1 - v.val 0) * (b.val j).val := by
  exact Fin.append_right v.val (fun l ↦ affMap v (b.val l).val) j

/-! ## A fixed typical fibre -/

private def reference (n : ℕ) : Conf n ℂ :=
  ⟨fun i ↦ (i.val : ℂ), fun _ _ e ↦ Fin.ext (Nat.cast_injective (R := ℂ) e)⟩

-- Vary the interpolation parameter in the complex plane rather than on the real segment:
-- each pair of retained labels excludes at most one parameter. This connectivity input
-- does not use local triviality or a homotopy exact sequence.
private lemma connect (u v : Conf n ℂ) : Joined u v := by
  classical
  let a (t : ℂ) (i : Fin n) := u.val i + t * (v.val i - u.val i)
  let bad := {t : ℂ | ¬ Injective (a t)}
  let pole (p : Fin n × Fin n) := (u.val p.2 - u.val p.1) /
    ((v.val p.1 - u.val p.1) - (v.val p.2 - u.val p.2))
  have finite : bad.Finite := (finite_range pole).subset (by
    intro t ht; obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.mp ht
    change u.val i + t * _ = u.val j + t * _ at e
    have eq : t * ((v.val i - u.val i) - (v.val j - u.val j)) = u.val j - u.val i := by
      linear_combination e
    have hd : (v.val i - u.val i) - (v.val j - u.val j) ≠ 0 := by
      intro h; rw [h, mul_zero] at eq; exact ne (u.property (by linear_combination eq))
    exact ⟨(i, j), (div_eq_iff hd).mpr eq.symm⟩)
  have ok0 : (0 : ℂ) ∈ badᶜ := fun h ↦ h (by simpa [a] using u.property)
  have ok1 : (1 : ℂ) ∈ badᶜ := fun h ↦ h (by simpa [a] using v.property)
  have pc := Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
    (by rw [Complex.rank_real_complex]; norm_num) finite.countable
  let c := (pc.joinedIn 0 ok0 1 ok1).somePath
  refine ⟨⟨⟨fun t ↦ ⟨a (c t), not_not.mp ((pc.joinedIn 0 ok0 1 ok1).somePath_mem t)⟩, ?_⟩, ?_, ?_⟩⟩
  · apply Continuous.subtype_mk; apply continuous_pi; intro i; unfold a; fun_prop
  · apply Subtype.ext; funext i; simp [a, c]
  · apply Subtype.ext; funext i; simp [a, c]

private lemma ambient_exists (u v : Conf n ℂ) : ∃ H : ℂ ≃ₜ ℂ, ∀ i, H (u.val i) = v.val i := by
  let R (w : Conf n ℂ) := ∃ H : ℂ ≃ₜ ℂ, ∀ i, H (u.val i) = w.val i
  have stable {w : Conf n ℂ} (x : chartDomain w) : R w ↔ R x.val := by
    constructor
    · rintro ⟨h, e⟩; exact ⟨h.trans (ambientMove w x), fun i ↦ (congrArg (ambientMove w x)
        (e i)).trans (move_mark w x i)⟩
    · rintro ⟨h, e⟩; exact ⟨h.trans (ambientMove w x).symm, fun i ↦ (congrArg (ambientMove w x).symm
        (e i)).trans ((ambientMove w x).symm_apply_eq.mpr (move_mark w x i).symm)⟩
  have op : IsOpen {w | R w} := isOpen_iff_forall_mem_open.mpr fun w hw ↦
    ⟨chartDomain w, fun z hz ↦ (stable ⟨z, hz⟩).mp hw, chartDomain_open w, mem_chartDomain w⟩
  have cl : IsOpen {w | ¬ R w} := isOpen_iff_forall_mem_open.mpr fun w hw ↦
    ⟨chartDomain w, fun z hz h ↦ hw ((stable ⟨z, hz⟩).mpr h), chartDomain_open w, mem_chartDomain w⟩
  have : PathConnectedSpace (Conf n ℂ) := ⟨⟨u⟩, connect⟩
  have c : IsClopen {w | R w} := ⟨isOpen_compl_iff.mp cl, op⟩
  change v ∈ {w | R w}; rw [c.eq_univ ⟨u, Homeomorph.refl _, fun _ ↦ rfl⟩]; trivial

private def fixedChart (k : ℕ) (u w : Conf n ℂ) :
    (forget n k) ⁻¹' chartDomain u ≃ₜ chartDomain u × Conf k (puncturedPlane w) :=
  (localChart k u).trans ((Homeomorph.refl _).prodCongr
    (mapTuple (transport (ambient_exists u w).choose (ambient_exists u w).choose_spec)))

theorem local_product (k : ℕ) (w u : Conf n ℂ) : ∃ U : Set (Conf n ℂ), u ∈ U ∧ IsOpen U ∧
    IsHomeomorphicTrivialFiberBundle (Conf k (puncturedPlane w))
      (U.restrictPreimage (forget n k)) :=
  ⟨chartDomain u, mem_chartDomain u, chartDomain_open u, fixedChart k u w, fun _ ↦ rfl⟩

/-! ## Forgetting a point is not a covering map -/

private def displaced (k : ℕ) (u : Conf n ℂ) (t : ℝ) : Conf k (puncturedPlane u) where
  val j := ⟨far u j + (t : ℂ) * Complex.I, by
    rintro ⟨i, e⟩; have eq := congrArg Complex.re e
    have h : (u.val i).re = bound u + 1 + (j.val : ℝ) := by simpa [far] using eq
    have := le_bound u i; have := Complex.re_le_norm (u.val i)
    have : 0 ≤ (j.val : ℝ) := by positivity
    linarith⟩
  property := by
    intro i j e; have he := congrArg (fun z : puncturedPlane u ↦ z.val) e
    exact (freeSlots u k).property (Subtype.ext (add_right_cancel he))

private def translateFamily (k : ℕ) (u : Conf n ℂ) : C(ℝ, Conf (n + k) ℂ) where
  toFun t := join u (displaced k u t)
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i; induction i using Fin.addCases with
    | left i => exact continuous_const.congr fun t ↦ (Fin.append_left ..).symm
    | right j =>
      have c : Continuous (fun t : ℝ ↦ far u j + (t : ℂ) * Complex.I) := by fun_prop
      exact c.congr fun t ↦ (Fin.append_right u.val (fun l ↦ far u l + (t : ℂ) * Complex.I) j).symm

/-- **Forgetting planar configuration points is a covering only when none is forgotten.**

For nonnegative integers $n$ and $k$, the projection forgetting the last $k$ entries of an
ordered configuration of $n+k$ distinct points in the complex plane is a covering map if and
only if $k=0$. When points are forgotten their positions vary in the punctured plane; they are
not discrete choices of labels on a fixed finite set.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §4.2, pp. 376–377 (definition of local triviality), and §4.K,
Example 4K.4, p. 481 (unordered point coordinates), as background. The assertion for ordered
planar configurations is derived here. -/
lemma covering_iff (n k : ℕ) : IsCoveringMap (forget n k) ↔ k = 0 := by
  constructor
  · intro h; by_contra hk
    let u := reference n; let c := translateFamily k u
    have e : (c : ℝ → Conf (n + k) ℂ) = fun _ ↦ c 0 := h.eq_of_comp_eq c.continuous
      continuous_const (funext fun t ↦ (join_base u (displaced k u t)).trans
        (join_base u (displaced k u 0)).symm) 0 rfl
    let j : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have ht := congrArg (fun a : Conf (n + k) ℂ ↦ a.val (Fin.natAdd n j)) (congrFun e 1)
    change (Fin.append u.val (fun l ↦ far u l + ((1 : ℝ) : ℂ) * Complex.I)) _ =
      (Fin.append u.val (fun l ↦ far u l + ((0 : ℝ) : ℂ) * Complex.I)) _ at ht
    rw [Fin.append_right, Fin.append_right] at ht; simpa using add_left_cancel ht
  · rintro rfl
    have eq : (forget n 0 : _ → Conf n ℂ) = id := by
      funext a; apply Subtype.ext; funext i; exact congrArg a.val (Fin.ext rfl)
    rw [eq]; exact (Homeomorph.refl _).isCoveringMap

/-! ## Bundle trivializations with a common fibre -/

private def localData {Z B F : Type*} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F]
    (p : C(Z, B)) (s : Set B) (hs : IsOpen s) (c : p ⁻¹' s ≃ₜ s × F)
    (hproj : ∀ a, (c a).1.val = p a.val) (f₀ : F) (z₀ : Z) : Bundle.Trivialization F p := by
  classical
  let f (z : Z) : B × F := (p z, if h : p z ∈ s then (c ⟨z, h⟩).2 else f₀)
  let i (y : B × F) : Z := if h : y.1 ∈ s then (c.symm (⟨y.1, h⟩, y.2)).val else z₀
  have hi (y : B × F) (hy : y.1 ∈ s) : i y = (c.symm (⟨y.1, hy⟩, y.2)).val := by simp [i, hy]
  have hf (z : Z) (hz : p z ∈ s) : f z = (p z, (c ⟨z, hz⟩).2) := by simp [f, hz]
  have eq (z : Z) (hz : p z ∈ s) : ((⟨p z, hz⟩ : s), (c ⟨z, hz⟩).2) = c ⟨z, hz⟩ :=
    Prod.ext (Subtype.ext (hproj ⟨z, hz⟩).symm) rfl
  refine {toFun := f, invFun := i, source := p ⁻¹' s, target := s ×ˢ univ,
          baseSet := s, source_eq := rfl, target_eq := rfl, open_baseSet := hs,
          open_source := hs.preimage p.continuous, open_target := hs.prod isOpen_univ,
          proj_toFun := fun _ _ ↦ rfl, map_source' := fun _ hz ↦ ⟨hz, trivial⟩,
          map_target' := ?_, left_inv' := ?_, right_inv' := ?_,
          continuousOn_toFun := ?_, continuousOn_invFun := ?_}
  · intro y hy; rw [hi y hy.1]; exact (c.symm (⟨y.1, hy.1⟩, y.2)).property
  · intro z hz; rw [hf z hz, hi (p z, (c ⟨z, hz⟩).2) hz, eq z hz, c.symm_apply_apply]
  · intro y hy; let t : s × F := (⟨y.1, hy.1⟩, y.2)
    have e := c.apply_symm_apply t
    have h : p (c.symm t).val ∈ s := (c.symm t).property
    rw [hi y hy.1]; change f (c.symm t).val = y; rw [hf _ h]
    exact Prod.ext ((hproj _).symm.trans (congrArg (fun q : s × F ↦ q.1.val) e))
      (congrArg (fun q : s × F ↦ q.2) e)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((p.continuous.comp continuous_subtype_val).prodMk
      (continuous_snd.comp c.continuous)).congr fun z ↦ (hf z.val z.property).symm
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let q (y : s ×ˢ (univ : Set F)) : s × F := (⟨y.val.1, y.property.1⟩, y.val.2)
    have cq : Continuous q := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
    exact (continuous_subtype_val.comp (c.symm.continuous.comp cq)).congr
      fun y ↦ (hi y.val y.2.1).symm

private def typicalChart (k : ℕ) (w u : Conf n ℂ) :
    Bundle.Trivialization (Conf k (puncturedPlane w)) (forget n k) :=
  localData (forget n k) (chartDomain u) (chartDomain_open u) (fixedChart k u w)
    (fun _ ↦ rfl) (freeSlots w k) (extend n k u)

/-- **Forgetting planar points is a fibre bundle with a fixed punctured-plane fibre.**

Fix any model configuration $w$ of $n$ distinct complex points. The projection that forgets
the last $k$ points of an ordered $(n+k)$-point configuration has a local bundle
trivialization at every retained tuple, with the same typical fibre throughout: the ordered
configurations of $k$ distinct points in the complement of $w$. The trivialization is over the
retained tuple. The fixed model $w$ need not be the center of the chart.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §4.2, pp. 376–377 (definition of local triviality), and §4.K,
Example 4K.4, p. 481 (unordered point coordinates), as background. The assertion for ordered
planar configurations is derived here. -/
theorem forgetful_bundle (k : ℕ) (w u : Conf n ℂ) :
    ∃ e : Bundle.Trivialization (Conf k (puncturedPlane w)) (forget n k), u ∈ e.baseSet :=
  ⟨typicalChart k w u, mem_chartDomain u⟩


end ConfigurationProjection
