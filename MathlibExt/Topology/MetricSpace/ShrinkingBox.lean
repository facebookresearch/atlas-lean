/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! # Coordinate boxes and sign choices in the supremum norm -/

public noncomputable section
open Set Filter Topology
namespace ShrinkingBox
variable (r : ℕ → ℝ)

/- The topology on this set is inherited from the bounded sequences, not the product. -/
@[expose] def box : Set (lp (fun _ : ℕ => ℝ) ⊤) := {x | ∀ n, |x n| ≤ r n}

@[expose] def endpoints : Set (lp (fun _ : ℕ => ℝ) ⊤) := {x | ∀ n, |x n| = r n}

private def put (hr : Tendsto r atTop (𝓝 0)) (u : ∀ n, Icc (-(r n)) (r n)) :
    lp (fun _ : ℕ => ℝ) ⊤ :=
  ⟨fun n => (u n : ℝ), memℓp_infty (by
    obtain ⟨M, hM⟩ := hr.bddAbove_range
    exact ⟨M, fun _ ⟨n, hn⟩ => hn ▸ (abs_le.mpr (u n).property).trans (hM (mem_range_self n))⟩)⟩

private lemma put_apply (hr : Tendsto r atTop (𝓝 0)) (u : ∀ n, Icc (-(r n)) (r n)) (n : ℕ) :
    put r hr u n = u n := rfl

private lemma continuous_put (hr : Tendsto r atTop (𝓝 0)) : Continuous (put r hr) := by
  apply continuous_iff_continuousAt.mpr; intro u
  apply Metric.continuousAt_iff'.mpr; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually_lt_const (by linarith : 0 < ε / 4))
  have head : ∀ᶠ v in 𝓝 u, ∀ i ∈ Finset.range N, |(v i : ℝ) - (u i : ℝ)| < ε / 2 := by
    apply (Finset.range N).eventually_all.mpr; intro i _
    have hi : Continuous fun v : ∀ n, Icc (-(r n)) (r n) => (v i : ℝ) :=
      continuous_subtype_val.comp (continuous_apply (A := fun n => ↥(Icc (-(r n)) (r n))) i)
    exact Metric.tendsto_nhds.mp (hi.tendsto u) _ (half_pos hε)
  filter_upwards [head] with v hv
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (lp.norm_le_of_forall_le' (ε / 2) ?_) (half_lt_self hε)
  intro i; change |(v i : ℝ) - (u i : ℝ)| ≤ ε / 2
  by_cases hi : i < N
  · exact (hv i (Finset.mem_range.mpr hi)).le
  · have h := hN i (not_lt.mp hi)
    exact (abs_sub _ _).trans (by
      linarith [abs_le.mpr (v i).property, abs_le.mpr (u i).property])

/-- **A box with shrinking radii has its product topology in the supremum norm.**
Let the real radii $r_n$ tend to zero. Give $\prod_n[-r_n,r_n]$ its product topology, and give the
box of real sequences satisfying $|x_n|\le r_n$ the supremum norm of $\ell^\infty$.
Sending a tuple to the sequence with exactly those coordinates is a homeomorphism. Zero
radii give one-point factors; if a radius is negative, both spaces are empty. No summability
of the radii is needed.

Source: Derived here in solving the compactness problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§18, Problem 18.4x, p. 99, which asks only whether the dyadic box is compact. -/
def productHomeomorph (hr : Tendsto r atTop (𝓝 0)) :
    (∀ n, Icc (-(r n)) (r n)) ≃ₜ box r where
  toFun u := ⟨put r hr u, fun i => abs_le.mpr (u i).property⟩
  invFun x i := ⟨x.val i, abs_le.mp (x.property i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_put r hr).subtype_mk _
  continuous_invFun := continuous_pi fun i =>
    (((lp.lipschitzWith_one_eval ⊤ i).continuous.comp continuous_subtype_val).subtype_mk _)

@[simp] lemma productHomeomorph_apply (hr : Tendsto r atTop (𝓝 0))
    (u : ∀ n, Icc (-(r n)) (r n)) (n : ℕ) : (productHomeomorph r hr u).val n = u n := by
  unfold productHomeomorph; exact put_apply r hr u n

/-- **A coordinate box of bounded sequences is compact exactly when its radii tend to zero.**
For any sequence of nonnegative real numbers $r_n$, consider all bounded real sequences
$x$ satisfying $|x_n|\le r_n$ at every coordinate, with the supremum norm. This set is
compact if and only if $r_n\to0$. In particular, the box with successive radii
$1/2,1/4,1/8,\ldots$ is compact: the book's first radius is $1/2$, so $r_n=2^{-(n+1)}$
when indexing from $n=0$.

Source: Compactness of the dyadic box is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§18, Problem 18.4x, p. 99. The criterion for general radii and its necessity are derived here. -/
theorem compact_iff (h₀ : ∀ n, 0 ≤ r n) : IsCompact (box r) ↔ Tendsto r atTop (𝓝 0) := by
  constructor
  · intro hc
    let _ : CompactSpace (box r) := isCompact_iff_compactSpace.mp hc
    let z : box r := ⟨0, by simpa [box] using h₀⟩
    let u (n : ℕ) : box r := ⟨lp.single ⊤ n (r n), by
      intro j; by_cases hj : j = n
      · subst j; rw [lp.single_apply_self, abs_of_nonneg (h₀ n)]
      · rw [lp.single_apply_ne _ _ _ hj, abs_zero]; exact h₀ j⟩
    let read (x : box r) : ℕ → ℝ := fun n => x.val n
    have cont : Continuous read := continuous_pi fun n =>
      (lp.lipschitzWith_one_eval ⊤ n).continuous.comp continuous_subtype_val
    have inj : Function.Injective read := by
      intro x y h; exact Subtype.ext (lp.ext h)
    have emb := cont.isClosedEmbedding inj
    have lim : Tendsto u atTop (𝓝 z) := by
      apply emb.isEmbedding.tendsto_nhds_iff.mpr; apply tendsto_pi_nhds.mpr; intro i
      apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop i] with n hn
      exact (lp.single_apply_ne (E := fun _ : ℕ => ℝ) ⊤ n (r n) (ne_of_lt hn)).symm
    have norms := (continuous_norm.comp continuous_subtype_val).continuousAt.tendsto.comp lim
    change Tendsto (fun n => ‖lp.single (E := fun _ : ℕ => ℝ) ⊤ n (r n)‖) atTop
      (𝓝 ‖(0 : lp _ ⊤)‖) at norms
    simpa only [lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs, abs_of_nonneg (h₀ _),
      norm_zero] using norms
  · intro hr; exact isCompact_iff_compactSpace.mpr (productHomeomorph r hr).compactSpace

private def signs (h₀ : ∀ n, 0 < r n) (b : ℕ → Bool)
    (i : ℕ) : Icc (-(r i)) (r i) := if b i then ⟨r i, by constructor <;> linarith [h₀ i]⟩
    else ⟨-(r i), by constructor <;> linarith [h₀ i]⟩

private def signed (hr : Tendsto r atTop (𝓝 0)) (h₀ : ∀ n, 0 < r n) (b : ℕ → Bool) : endpoints r :=
  ⟨(productHomeomorph r hr (signs r h₀ b)).val, fun i => by
    rw [productHomeomorph_apply]; unfold signs; split <;> simp [abs_of_pos (h₀ i)]⟩

/-- **The endpoint sequences of a positive shrinking box form a Cantor set.**
Suppose $r_n>0$ and $r_n\to0$. With the supremum-norm topology, the bounded sequences
satisfying $|x_n|=r_n$ are homeomorphic to the middle-thirds Cantor set in $[0,1]$.
The ternary digits $0$ and $2$ specify the negative and positive endpoints respectively.

Source: The existence of a homeomorphism for the radii $1/2,1/4,1/8,\ldots$ is posed as an
exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§18, Problem 18.5x, p. 99. The first radius is $1/2$, so $r_n=2^{-(n+1)}$ for $n\ge0$.
The Cantor set is defined in §2, p. 15. The specified digit-to-sign map and the extension to
arbitrary positive radii tending to zero are derived here. -/
def cantorHomeomorph (hr : Tendsto r atTop (𝓝 0)) (h₀ : ∀ n, 0 < r n) :
    cantorSet ≃ₜ endpoints r := by
  let e : (ℕ → Bool) ≃ endpoints r :=
    { toFun := signed r hr h₀
      invFun := fun x i => decide (0 < x.val i)
      left_inv := by
        intro b; funext i; change decide (0 < (signs r h₀ b i : ℝ)) = b i
        cases h : b i <;> simp [signs, h, h₀ i, (h₀ i).le]
      right_inv := by
        intro x; apply Subtype.ext; apply lp.ext; funext i
        change (signs r h₀ (fun j => decide (0 < x.val j)) i : ℝ) = x.val i
        have hx := x.property i
        by_cases hi : 0 < x.val i
        · simpa [signs, hi, abs_of_pos hi] using hx.symm
        · simpa [signs, hi, abs_of_nonpos (not_lt.mp hi)] using congrArg Neg.neg hx.symm }
  refine cantorSetHomeomorphNatToBool.trans (Continuous.homeoOfEquivCompactToT2 (f := e) ?_)
  apply Continuous.subtype_mk
  apply continuous_subtype_val.comp; apply (productHomeomorph r hr).continuous.comp
  apply continuous_pi; intro i
  exact ((continuous_of_discreteTopology (f := fun v : Bool =>
    signs r h₀ (fun _ => v) i)).comp (continuous_apply i))

@[simp] lemma cantorHomeomorph_apply (hr : Tendsto r atTop (𝓝 0)) (h₀ : ∀ n, 0 < r n)
    (c : cantorSet) (i : ℕ) : (cantorHomeomorph r hr h₀ c).val i =
      if cantorSetHomeomorphNatToBool c i then r i else -(r i) := by
  change (signs r h₀ (cantorSetHomeomorphNatToBool c) i : ℝ) = _
  unfold signs; split <;> rfl

/- The book indexes by the positive integers, so Lean coordinate zero is the book's first one. -/
theorem dyadic :
    IsCompact (box (fun n => (1 / 2 : ℝ) ^ (n + 1))) ∧
      Nonempty (cantorSet ≃ₜ endpoints (fun n => (1 / 2 : ℝ) ^ (n + 1))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h' : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using h.mul_const (1 / 2 : ℝ)
  exact ⟨(compact_iff _ (fun _ => by positivity)).mpr h',
    ⟨cantorHomeomorph _ h' fun _ => by positivity⟩⟩

end ShrinkingBox
