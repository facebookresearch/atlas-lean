/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Analysis.FunctionalAnalysis.IntConvolution
public import MathlibExt.ControlTheory.Signals.DiscreteConv
public import MathlibExt.ControlTheory.Signals.NatTime
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The bilateral and one-sided z-transforms

For a complex sequence on `ℤ`, `zTransform` sums `x n * z ^ (-n)`, with an
integer exponent. Its region of convergence `roc` excludes zero and requires
absolute summability. `rocRadii` is order-connected: every radius between two
admissible radii is admissible. The general result does not classify the inner and
outer endpoints or their inclusion. For `a ≠ 0`, the right-sided and signed
left-sided geometric sequences with parameter `a` have the same rational formula
on disjoint regions of convergence.

`zTransform_intConv` factors the transform of the native integer convolution
on the common ROC. `zTransformOneSided_advance` records the initial value term
for the one-sided transform (the bilateral transform of a zero extension).

## References

* M. Vetterli, J. Kovačević, and V. K. Goyal, *Foundations of Signal Processing*,
  Cambridge University Press, 2014, [free version v1.1](https://fourierandwavelets.org/FSP_v1.1_2014.pdf),
  §3.5, Definition 3.12, equations (3.128a,b) and (3.137), and Example 3.23.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.ZTransform

open MathlibExt.Analysis.FunctionalAnalysis.IntConvolution (intConv)
open scoped BigOperators

set_option warningAsError true

/-- The weighted term at integer index `n` of the bilateral z-transform at `z`. -/
noncomputable def zTerm (x : ℤ → ℂ) (z : ℂ) (n : ℤ) : ℂ :=
  x n * z ^ (-n)

/-- The bilateral z-transform as a `tsum`. Its analytic domain is `roc x`;
no transform interpretation is asserted outside that domain. -/
noncomputable def zTransform (x : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, zTerm x z n

/-- The absolute region of convergence of the bilateral z-transform, excluding zero. -/
def roc (x : ℤ → ℂ) : Set ℂ :=
  {z | z ≠ 0 ∧ Summable fun n : ℤ => ‖zTerm x z n‖}

/-- The positive radii at which the weighted norms are summable. -/
def rocRadii (x : ℤ → ℂ) : Set ℝ :=
  {r | 0 < r ∧ Summable fun n : ℤ => ‖x n‖ * r ^ (-n)}

/-- At a point in the ROC the bilateral series is summable. -/
theorem summable_zTerm {x : ℤ → ℂ} {z : ℂ} (hz : z ∈ roc x) :
    Summable (zTerm x z) :=
  hz.2.of_norm

/-- Membership in the absolute ROC is determined by the radius of the evaluation point. -/
theorem mem_roc_iff_norm_mem_rocRadii {x : ℤ → ℂ} {z : ℂ} :
    z ∈ roc x ↔ ‖z‖ ∈ rocRadii x := by
  change (z ≠ 0 ∧ Summable fun n : ℤ => ‖zTerm x z n‖) ↔
    (0 < ‖z‖ ∧ Summable fun n : ℤ => ‖x n‖ * ‖z‖ ^ (-n))
  simp only [zTerm, norm_mul, norm_zpow, norm_pos_iff]

/-- Points of equal norm are either both in the ROC or both outside it. -/
theorem mem_roc_iff_of_norm_eq {x : ℤ → ℂ} {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    z ∈ roc x ↔ w ∈ roc x := by
  rw [mem_roc_iff_norm_mem_rocRadii, mem_roc_iff_norm_mem_rocRadii, h]

/-- Every nonnegative real radius can be tested on the nonnegative real axis in `ℂ`. -/
theorem ofReal_mem_roc_iff {x : ℤ → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ∈ roc x ↔ r ∈ rocRadii x := by
  rw [mem_roc_iff_norm_mem_rocRadii, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

-- Split the integer index into `n` and `-(n + 1)` for `n : ℕ`.
private def signedIndex : ℕ ⊕ ℕ ≃ ℤ where
  toFun := fun
    | .inl n => Int.ofNat n
    | .inr n => Int.negSucc n
  invFun := fun
    | .ofNat n => .inl n
    | .negSucc n => .inr n
  left_inv := fun i => by cases i <;> rfl
  right_inv := fun i => by cases i <;> rfl

private theorem summable_int_iff_parts {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} :
    Summable f ↔ (Summable fun n : ℕ => f (n : ℤ)) ∧
      (Summable fun n : ℕ => f (Int.negSucc n)) := by
  constructor
  · intro hs
    exact ⟨hs.comp_injective (show Function.Injective Int.ofNat from
      fun _ _ he => Int.ofNat.inj he), hs.comp_injective (show Function.Injective Int.negSucc from
      fun _ _ he => Int.negSucc.inj he)⟩
  · rintro ⟨hp, hn⟩
    exact (signedIndex.summable_iff (f := f)).mp (Summable.sum (f ∘ signedIndex) hp hn)

private theorem tsum_int_parts {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T2Space E] (f : ℤ → E)
    (hp : Summable fun n : ℕ => f (n : ℤ)) (hn : Summable fun n : ℕ => f (Int.negSucc n)) :
    (∑' n : ℤ, f n) = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) :=
  ((signedIndex.hasSum_iff (f := f)).mp (hp.hasSum.sum hn.hasSum)).tsum_eq

private theorem intNegSucc_lt_zero (n : ℕ) : Int.negSucc n < 0 := by
  change -((n + 1 : ℕ) : ℤ) < 0
  omega

private theorem real_zpow_neg_natCast (r : ℝ) (n : ℕ) : r ^ (-(n : ℤ)) = r⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Every radius between two radii in the absolute ROC is also in the ROC.
The nonnegative indices are dominated at the smaller radius, and the negative indices
at the larger radius. -/
theorem mem_rocRadii_of_between {x : ℤ → ℂ} {a b r : ℝ} (ha : a ∈ rocRadii x)
    (hb : b ∈ rocRadii x) (har : a ≤ r) (hrb : r ≤ b) : r ∈ rocRadii x := by
  have hr : 0 < r := ha.1.trans_le har
  refine ⟨hr, summable_int_iff_parts.mpr ⟨?_, ?_⟩⟩
  · refine Summable.of_norm_bounded (summable_int_iff_parts.mp ha.2).1 fun n => ?_
    simp only [real_zpow_neg_natCast]
    have hInv : r⁻¹ ≤ a⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le ha.1 har
    have hNonneg := pow_nonneg (inv_nonneg.mpr hr.le) n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hNonneg)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hInv n)
      (norm_nonneg _)
  · refine Summable.of_norm_bounded (summable_int_iff_parts.mp hb.2).2 fun n => ?_
    change ‖‖x (Int.negSucc n)‖ * r ^ ((n + 1 : ℕ) : ℤ)‖ ≤
      ‖x (Int.negSucc n)‖ * b ^ ((n + 1 : ℕ) : ℤ)
    simp only [zpow_natCast]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrb _) (norm_nonneg _)

/-- The set of positive radii in the absolute ROC is an interval, possibly empty or a singleton. -/
theorem ordConnected_rocRadii (x : ℤ → ℂ) : Set.OrdConnected (rocRadii x) := by
  refine ⟨?_⟩
  intro a ha b hb r hr
  exact mem_rocRadii_of_between ha hb hr.1 hr.2

/-- The right-sided geometric sequence: `a ^ n` for `n ≥ 0`, and zero before that. -/
noncomputable def geomRight (a : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then a ^ n else 0

/-- The signed left-sided geometric sequence: `-(a ^ n)` for `n < 0`, and zero from `0` on. -/
noncomputable def geomLeft (a : ℂ) (n : ℤ) : ℂ :=
  if n < 0 then -(a ^ n) else 0

private theorem zTerm_geomRight_nat (a z : ℂ) (n : ℕ) :
    zTerm (geomRight a) z (n : ℤ) = (a / z) ^ n := by
  simp only [zTerm, geomRight, ite_eq_left (show 0 ≤ (n : ℤ) by omega), zpow_neg, zpow_natCast,
    ← inv_pow, ← mul_pow, div_eq_mul_inv]

private theorem zTerm_geomRight_negSucc (a z : ℂ) (n : ℕ) :
    zTerm (geomRight a) z (Int.negSucc n) = 0 := by
  simp only [zTerm, geomRight, ite_eq_right (not_le_of_gt (intNegSucc_lt_zero n)), zero_mul]

private theorem zTerm_geomLeft_nat (a z : ℂ) (n : ℕ) :
    zTerm (geomLeft a) z (n : ℤ) = 0 := by
  simp only [zTerm, geomLeft, ite_eq_right (show ¬ (n : ℤ) < 0 by omega), zero_mul]

private theorem zTerm_geomLeft_negSucc (a z : ℂ) (n : ℕ) :
    zTerm (geomLeft a) z (Int.negSucc n) = -((z / a) ^ (n + 1)) := by
  unfold zTerm geomLeft
  rw [ite_eq_left (intNegSucc_lt_zero n), neg_mul]
  change -(a ^ (-((n + 1 : ℕ) : ℤ)) * z ^ ((n + 1 : ℕ) : ℤ)) = _
  simp only [zpow_neg, zpow_natCast, ← inv_pow, mul_comm a⁻¹ z, ← mul_pow, div_eq_mul_inv]

private theorem summable_norm_geom_iff (q : ℂ) :
    (Summable fun n : ℕ => ‖q ^ n‖) ↔ ‖q‖ < 1 := by
  simpa only [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using
    (summable_geometric_iff_norm_lt_one (ξ := ‖q‖))

/-- The right-sided geometric sequence converges absolutely exactly outside `‖a‖`. -/
theorem mem_roc_geomRight_iff {a z : ℂ} : z ∈ roc (geomRight a) ↔ ‖a‖ < ‖z‖ := by
  have hs : (Summable fun n : ℤ => ‖zTerm (geomRight a) z n‖) ↔ ‖a / z‖ < 1 := by
    rw [summable_int_iff_parts]
    simp only [zTerm_geomRight_nat, zTerm_geomRight_negSucc, norm_zero, summable_zero,
      and_true, summable_norm_geom_iff]
  change (z ≠ 0 ∧ Summable fun n : ℤ => ‖zTerm (geomRight a) z n‖) ↔ ‖a‖ < ‖z‖
  rw [hs]
  by_cases hz : z = 0
  · simp [hz, not_lt_of_ge (norm_nonneg a)]
  · rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz), one_mul]
    exact and_iff_right hz

/-- For `a ≠ 0`, the signed left-sided geometric sequence converges absolutely exactly at
nonzero points strictly inside `‖a‖`. -/
theorem mem_roc_geomLeft_iff {a z : ℂ} (ha : a ≠ 0) :
    z ∈ roc (geomLeft a) ↔ 0 < ‖z‖ ∧ ‖z‖ < ‖a‖ := by
  have ht : (Summable fun n : ℕ => ‖(z / a) ^ (n + 1)‖) ↔
      (Summable fun n : ℕ => ‖(z / a) ^ n‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖(z / a) ^ n‖) 1)
  have hs : (Summable fun n : ℤ => ‖zTerm (geomLeft a) z n‖) ↔ ‖z / a‖ < 1 := by
    rw [summable_int_iff_parts]
    simp only [zTerm_geomLeft_nat, zTerm_geomLeft_negSucc, norm_zero, norm_neg, summable_zero,
      true_and, ht, summable_norm_geom_iff]
  change (z ≠ 0 ∧ Summable fun n : ℤ => ‖zTerm (geomLeft a) z n‖) ↔
    0 < ‖z‖ ∧ ‖z‖ < ‖a‖
  rw [hs, ← norm_pos_iff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr ha), one_mul]

/-- For `a ≠ 0`, the right-sided and signed left-sided geometric sequences have different regions
of convergence. -/
theorem roc_geomRight_ne_geomLeft {a : ℂ} (ha : a ≠ 0) :
    roc (geomRight a) ≠ roc (geomLeft a) := by
  let z : ℂ := ((‖a‖ + 1 : ℝ) : ℂ)
  have hnonneg : 0 ≤ ‖a‖ + 1 := add_nonneg (norm_nonneg a) zero_le_one
  have hlarge : ‖a‖ < ‖z‖ := by
    change ‖a‖ < ‖((‖a‖ + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact lt_add_of_pos_right _ zero_lt_one
  intro heq
  have hm := mem_roc_geomRight_iff.mpr hlarge
  rw [heq] at hm
  exact (lt_asymm hlarge) ((mem_roc_geomLeft_iff ha).mp hm).2

/-- On its exterior ROC, the right-sided geometric transform is `z / (z - a)`. -/
theorem zTransform_geomRight {a z : ℂ} (h : z ∈ roc (geomRight a)) :
    zTransform (geomRight a) z = z / (z - a) := by
  have hq : ‖a / z‖ < 1 := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr h.1), one_mul]
    exact mem_roc_geomRight_iff.mp h
  have hs := summable_int_iff_parts.mp h.2
  rw [zTransform, tsum_int_parts _ hs.1.of_norm hs.2.of_norm]
  simp only [zTerm_geomRight_nat, zTerm_geomRight_negSucc, tsum_zero, add_zero,
    tsum_geometric_of_norm_lt_one hq]
  have heq : 1 - a / z = (z - a) / z := by rw [sub_div, div_self h.1]
  rw [heq, inv_div]

/-- For `a ≠ 0`, the signed left-sided geometric transform is `z / (z - a)` on its interior ROC. -/
theorem zTransform_geomLeft {a z : ℂ} (ha : a ≠ 0) (h : z ∈ roc (geomLeft a)) :
    zTransform (geomLeft a) z = z / (z - a) := by
  have hlt := ((mem_roc_geomLeft_iff ha).mp h).2
  have hq : ‖z / a‖ < 1 := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr ha), one_mul]
    exact hlt
  have hne : z ≠ a := by
    intro e
    rw [e] at hlt
    exact (lt_irrefl _) hlt
  have heq : 1 - z / a = (a - z) / a := by rw [sub_div, div_self ha]
  have hs := summable_int_iff_parts.mp h.2
  calc
    zTransform (geomLeft a) z = ∑' n : ℕ, -(z / a) * (z / a) ^ n := by
      rw [zTransform, tsum_int_parts _ hs.1.of_norm hs.2.of_norm]
      simp only [zTerm_geomLeft_nat, zTerm_geomLeft_negSucc, tsum_zero, zero_add, pow_succ',
        neg_mul]
    _ = z / (z - a) := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hq, heq, inv_div]
      field_simp [ha, sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
      ring

private theorem zTerm_shift {z : ℂ} (hz : z ≠ 0) (m : ℤ) (x : ℤ → ℂ) (n : ℤ) :
    zTerm (ControlTheory.shiftₗ ℂ ℂ m x) z n = z ^ (-m) * zTerm x z (n - m) := by
  simp only [zTerm, ControlTheory.shiftₗ_apply]
  rw [mul_left_comm, ← zpow_add₀ hz, show -m + -(n - m) = -n by omega]

/-- An integer delay or advance does not change the absolute ROC. -/
theorem roc_shift (m : ℤ) (x : ℤ → ℂ) : roc (ControlTheory.shiftₗ ℂ ℂ m x) = roc x := by
  ext z
  change (z ≠ 0 ∧ Summable fun n : ℤ => ‖zTerm (ControlTheory.shiftₗ ℂ ℂ m x) z n‖) ↔
    (z ≠ 0 ∧ Summable fun n : ℤ => ‖zTerm x z n‖)
  refine and_congr_right fun hz => ?_
  simp only [zTerm_shift hz, norm_mul]
  have hc : ‖z ^ (-m)‖ ≠ 0 := (norm_pos_iff.mpr (zpow_ne_zero _ hz)).ne'
  rw [summable_mul_left_iff hc]
  exact (Equiv.subRight m).summable_iff (f := fun n => ‖zTerm x z n‖)

/-- On the absolute ROC, delaying by `m` multiplies the transform by `z ^ (-m)`. -/
theorem zTransform_shift {x : ℤ → ℂ} {z : ℂ} (hz : z ∈ roc x) (m : ℤ) :
    zTransform (ControlTheory.shiftₗ ℂ ℂ m x) z = z ^ (-m) * zTransform x z := by
  simp only [zTransform, zTerm_shift hz.1, tsum_mul_left]
  exact congrArg (fun s => z ^ (-m) * s) ((Equiv.subRight m).tsum_eq (zTerm x z))

-- Replace the output index and first input index `(n,k)` by the two input indices `(k,n-k)`.
private def convIndex : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := fun p => (p.2, p.1 - p.2)
  invFun := fun p => (p.1 + p.2, p.1)
  left_inv := fun p => Prod.ext (by change p.2 + (p.1 - p.2) = p.1; omega) rfl
  right_inv := fun p => Prod.ext rfl (by change p.1 + p.2 - p.1 = p.2; omega)

private theorem zTerm_mul_sub {z : ℂ} (hz : z ≠ 0) (h x : ℤ → ℂ) (n k : ℤ) :
    zTerm h z k * zTerm x z (n - k) = (h k * x (n - k)) * z ^ (-n) := by
  calc
    _ = (h k * x (n - k)) * (z ^ (-k) * z ^ (-(n - k))) := by unfold zTerm; ac_rfl
    _ = _ := by rw [← zpow_add₀ hz, show -k + -(n - k) = -n by omega]

private theorem summable_norm_mul_prod {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable fun i => ‖f i‖) (hg : Summable fun j => ‖g j‖) :
    Summable fun p : ι × κ => ‖f p.1 * g p.2‖ := by
  simp only [norm_mul]
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine ⟨fun i => hg.mul_left ‖f i‖, ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

private theorem summable_norm_convGrid {h x : ℤ → ℂ} {z : ℂ}
    (hh : z ∈ roc h) (hx : z ∈ roc x) :
    Summable fun p : ℤ × ℤ => ‖(h p.2 * x (p.1 - p.2)) * z ^ (-p.1)‖ := by
  simp only [← zTerm_mul_sub hh.1]
  exact convIndex.summable_iff.mpr (summable_norm_mul_prod hh.2 hx.2)

/-- At a point in both input ROCs, each native convolution coefficient is absolutely summable,
including the unweighted defining series at that coefficient. -/
theorem summable_norm_intConv {h x : ℤ → ℂ} {z : ℂ} (hh : z ∈ roc h) (hx : z ∈ roc x)
    (n : ℤ) : Summable fun k : ℤ => ‖h k * x (n - k)‖ := by
  have hs := (summable_norm_convGrid hh hx).prod_factor n
  have hc : ‖z ^ (-n)‖ ≠ 0 := (norm_pos_iff.mpr (zpow_ne_zero _ hh.1)).ne'
  have hs' : Summable fun k : ℤ => ‖h k * x (n - k)‖ * ‖z ^ (-n)‖ := by
    simpa only [norm_mul] using hs
  exact (summable_mul_right_iff hc).mp hs'

private theorem zTerm_intConv_eq_tsum (h x : ℤ → ℂ) (z : ℂ) (n : ℤ) :
    zTerm (intConv h x) z n = ∑' k : ℤ, (h k * x (n - k)) * z ^ (-n) := by
  rw [zTerm, intConv, tsum_mul_right]

/-- The absolute ROC of native integer convolution contains the intersection of the input ROCs. -/
theorem mem_roc_intConv {h x : ℤ → ℂ} {z : ℂ} (hh : z ∈ roc h) (hx : z ∈ roc x) :
    z ∈ roc (intConv h x) := by
  refine ⟨hh.1, ?_⟩
  have hs := summable_norm_convGrid hh hx
  refine Summable.of_norm_bounded hs.prod fun n => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), zTerm_intConv_eq_tsum]
  exact norm_tsum_le_tsum_norm (hs.prod_factor n)

/-- On the common absolute ROC, the transform of native integer convolution factors.
Absolute summability on the product index justifies regrouping by the output index. -/
theorem zTransform_intConv {h x : ℤ → ℂ} {z : ℂ} (hh : z ∈ roc h) (hx : z ∈ roc x) :
    zTransform (intConv h x) z = zTransform h z * zTransform x z := by
  have hGrid := (summable_norm_convGrid hh hx).of_norm
  have hProd := (summable_norm_mul_prod hh.2 hx.2).of_norm
  calc
    zTransform (intConv h x) z = ∑' n : ℤ, ∑' k : ℤ, (h k * x (n - k)) * z ^ (-n) := by
      simp only [zTransform, zTerm_intConv_eq_tsum]
    _ = ∑' p : ℤ × ℤ, (h p.2 * x (p.1 - p.2)) * z ^ (-p.1) := hGrid.tsum_prod.symm
    _ = ∑' p : ℤ × ℤ, zTerm h z p.1 * zTerm x z p.2 := by
      simp only [← zTerm_mul_sub hh.1]
      exact convIndex.tsum_eq (fun p => zTerm h z p.1 * zTerm x z p.2)
    _ = zTransform h z * zTransform x z :=
      ((summable_zTerm hh).tsum_mul_tsum (summable_zTerm hx) hProd).symm

private theorem zeroExt_of_neg (x : ℕ → ℂ) {n : ℤ} (hn : n < 0) :
    ControlTheory.zeroExt ℂ ℂ x n = 0 := by
  rw [ControlTheory.zeroExt_apply, ite_eq_right (not_le_of_gt hn)]

/-- The one-sided z-transform is the bilateral transform of the zero extension. -/
noncomputable def zTransformOneSided (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  zTransform (ControlTheory.zeroExt ℂ ℂ x) z

/-- The absolute ROC of the one-sided transform, again excluding zero. -/
def oneSidedRoc (x : ℕ → ℂ) : Set ℂ := roc (ControlTheory.zeroExt ℂ ℂ x)

private theorem zTerm_zeroExt_nat (x : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    zTerm (ControlTheory.zeroExt ℂ ℂ x) z (n : ℤ) = x n * z ^ (-(n : ℤ)) := by
  rw [zTerm, ControlTheory.zeroExt_apply_natCast]

private theorem zTerm_zeroExt_negSucc (x : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    zTerm (ControlTheory.zeroExt ℂ ℂ x) z (Int.negSucc n) = 0 := by
  rw [zTerm, zeroExt_of_neg x (intNegSucc_lt_zero n), zero_mul]

/-- Absolute convergence of the one-sided transform is summability of the natural-indexed
weighted norms at a nonzero evaluation point. -/
theorem mem_oneSidedRoc_iff {x : ℕ → ℂ} {z : ℂ} :
    z ∈ oneSidedRoc x ↔ z ≠ 0 ∧ Summable fun n : ℕ => ‖x n * z ^ (-(n : ℤ))‖ := by
  change (z ≠ 0 ∧ Summable fun n : ℤ => ‖zTerm (ControlTheory.zeroExt ℂ ℂ x) z n‖) ↔ _
  simp only [summable_int_iff_parts, zTerm_zeroExt_nat, zTerm_zeroExt_negSucc, norm_zero,
    summable_zero, and_true]

/-- The one-sided transform on its ROC, written directly as a series over `ℕ`. -/
theorem zTransformOneSided_eq_tsum {x : ℕ → ℂ} {z : ℂ} (hz : z ∈ oneSidedRoc x) :
    zTransformOneSided x z = ∑' n : ℕ, x n * z ^ (-(n : ℤ)) := by
  have hs := summable_int_iff_parts.mp hz.2
  rw [zTransformOneSided, zTransform, tsum_int_parts _ hs.1.of_norm hs.2.of_norm]
  simp only [zTerm_zeroExt_nat, zTerm_zeroExt_negSucc, tsum_zero, add_zero]

private theorem zTerm_advance {z : ℂ} (hz : z ≠ 0) (x : ℕ → ℂ) (n : ℕ) :
    x (n + 1) * z ^ (-(n : ℤ)) = z * (x (n + 1) * z ^ (-((n + 1 : ℕ) : ℤ))) := by
  calc
    _ = x (n + 1) * z ^ ((1 : ℤ) + -((n + 1 : ℕ) : ℤ)) := by
      rw [show (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega]
    _ = _ := by rw [zpow_add₀ hz, zpow_one, mul_left_comm]

/-- Advancing a one-sided sequence by one preserves absolute convergence at each point of
its ROC. -/
theorem mem_oneSidedRoc_advance {x : ℕ → ℂ} {z : ℂ} (h : z ∈ oneSidedRoc x) :
    z ∈ oneSidedRoc (fun n => x (n + 1)) := by
  obtain ⟨hz, hs⟩ := mem_oneSidedRoc_iff.mp h
  have ht : Summable fun n : ℕ => ‖x (n + 1) * z ^ (-((n + 1 : ℕ) : ℤ))‖ :=
    (summable_nat_add_iff 1).mpr hs
  refine mem_oneSidedRoc_iff.mpr ⟨hz, ?_⟩
  simpa only [zTerm_advance hz x, norm_mul] using ht.mul_left ‖z‖

/-- The one-sided transform of `n ↦ x (n + 1)` is `z * (X(z) - x 0)` on the absolute ROC of `x`.
The initial sample is subtracted because the advance omits it from the reindexed series. -/
theorem zTransformOneSided_advance {x : ℕ → ℂ} {z : ℂ} (h : z ∈ oneSidedRoc x) :
    zTransformOneSided (fun n => x (n + 1)) z = z * (zTransformOneSided x z - x 0) := by
  obtain ⟨hz, hs⟩ := mem_oneSidedRoc_iff.mp h
  have htail : (∑' n : ℕ, x (n + 1) * z ^ (-((n + 1 : ℕ) : ℤ))) =
      (∑' n : ℕ, x n * z ^ (-(n : ℤ))) - x 0 := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    simpa only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] using hs.of_norm.tsum_eq_zero_add.symm
  rw [zTransformOneSided_eq_tsum (mem_oneSidedRoc_advance h), zTransformOneSided_eq_tsum h]
  simp_rw [zTerm_advance hz x]
  rw [tsum_mul_left, htail]

private def natToIntEmbedding : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ he => Int.ofNat.inj he⟩

/-- At a nonnegative index the integer convolution of the two zero extensions is exactly
the finite causal sum; no convergence hypothesis is needed for this identity. -/
theorem intConv_zeroExt_nat (h x : ℕ → ℂ) (n : ℕ) :
    intConv (ControlTheory.zeroExt ℂ ℂ h) (ControlTheory.zeroExt ℂ ℂ x) (n : ℤ) =
      ControlTheory.causalConv h x n := by
  let s := (Finset.range (n + 1)).map natToIntEmbedding
  have hs : ∀ k ∉ s,
      ControlTheory.zeroExt ℂ ℂ h k * ControlTheory.zeroExt ℂ ℂ x ((n : ℤ) - k) = 0 := by
    intro k hk
    by_cases hk₀ : 0 ≤ k
    · by_cases hkn : k ≤ (n : ℤ)
      · exfalso
        have hk_eq : (k.toNat : ℤ) = k := by omega
        have hk_range : k.toNat < n + 1 := by omega
        exact hk (Finset.mem_map.mpr ⟨k.toNat, Finset.mem_range.mpr hk_range, hk_eq⟩)
      · rw [zeroExt_of_neg x (show (n : ℤ) - k < 0 by omega), mul_zero]
    · rw [zeroExt_of_neg h (lt_of_not_ge hk₀), zero_mul]
  unfold ControlTheory.causalConv
  rw [intConv, AdditiveCombinatorics.sumConv_apply, tsum_eq_sum hs]
  change (∑ k ∈ (Finset.range (n + 1)).map natToIntEmbedding,
    ControlTheory.zeroExt ℂ ℂ h k * ControlTheory.zeroExt ℂ ℂ x ((n : ℤ) - k)) = _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change ControlTheory.zeroExt ℂ ℂ h (k : ℤ) * ControlTheory.zeroExt ℂ ℂ x ((n : ℤ) - (k : ℤ)) = _
  rw [← Nat.cast_sub hk', ControlTheory.zeroExt_apply_natCast, ControlTheory.zeroExt_apply_natCast]

/-- The zero extension of the finite causal convolution agrees with native integer convolution
of the two zero extensions, including at negative indices. -/
theorem intConv_zeroExt (h x : ℕ → ℂ) :
    intConv (ControlTheory.zeroExt ℂ ℂ h) (ControlTheory.zeroExt ℂ ℂ x) =
      ControlTheory.zeroExt ℂ ℂ (ControlTheory.causalConv h x) := by
  funext n
  cases n with
  | ofNat n =>
    change intConv (ControlTheory.zeroExt ℂ ℂ h) (ControlTheory.zeroExt ℂ ℂ x) (n : ℤ) =
      ControlTheory.zeroExt ℂ ℂ (ControlTheory.causalConv h x) (n : ℤ)
    rw [intConv_zeroExt_nat, ControlTheory.zeroExt_apply_natCast]
  | negSucc n =>
    have hn := intNegSucc_lt_zero n
    rw [zeroExt_of_neg _ hn, intConv]
    calc
      _ = ∑' _ : ℤ, (0 : ℂ) := by
        apply tsum_congr
        intro k
        by_cases hk : k < 0
        · rw [zeroExt_of_neg h hk, zero_mul]
        · rw [zeroExt_of_neg x (show Int.negSucc n - k < 0 by omega), mul_zero]
      _ = 0 := tsum_zero

/-- The one-sided ROC of a causal convolution contains the common absolute ROC of its inputs. -/
theorem mem_oneSidedRoc_causalConv {h x : ℕ → ℂ} {z : ℂ} (hh : z ∈ oneSidedRoc h)
    (hx : z ∈ oneSidedRoc x) : z ∈ oneSidedRoc (ControlTheory.causalConv h x) := by
  change z ∈ roc (ControlTheory.zeroExt ℂ ℂ (ControlTheory.causalConv h x))
  rw [← intConv_zeroExt h x]
  exact mem_roc_intConv hh hx

/-- The one-sided transform of the finite causal convolution is the product of the one-sided
transforms on their common absolute ROC. -/
theorem zTransformOneSided_causalConv {h x : ℕ → ℂ} {z : ℂ} (hh : z ∈ oneSidedRoc h)
    (hx : z ∈ oneSidedRoc x) :
    zTransformOneSided (ControlTheory.causalConv h x) z =
      zTransformOneSided h z * zTransformOneSided x z := by
  change zTransform (ControlTheory.zeroExt ℂ ℂ (ControlTheory.causalConv h x)) z = _
  rw [← intConv_zeroExt h x]
  exact zTransform_intConv hh hx

end MathlibExt.Analysis.Fourier.ZTransform
