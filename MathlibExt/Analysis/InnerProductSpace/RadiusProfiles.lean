/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.InnerProductSpace.Convex
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks

/-!
# Reading weak limits from a squared radius profile

The limsup of the squared distance to each trial center records more than the minimum radius.
Sampling this profile far out on a ray recovers the limsup of a scalar projection. In a real
Hilbert space this gives a criterion for weak convergence using the profile of the original
sequence alone. A second criterion tests minima instead, but must use every subsequence.
-/

public section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace MathlibExt.HilbertRadius

/-- **Squared radius profile of a bounded sequence.**
For a sequence $u_n$ in a normed additive group, its profile at $z$ is the real limsup of
$\|u_n-z\|^2$. We use this real-valued profile for norm-bounded sequences, so the limsup is
finite and does not depend on any finite initial segment.

Source: defined here. -/
@[expose] noncomputable def profile {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) (z : E) : ℝ :=
  limsup (fun n ↦ ‖u n - z‖ ^ 2) atTop

private lemma affine_limsup {p : ℕ → ℝ} {B : ℝ} (hb : ∀ n, |p n| ≤ B) {a : ℝ} (ha : 0 ≤ a)
    (c : ℝ) : limsup (fun n ↦ a * p n + c) atTop = a * limsup p atTop + c := by
  have mono : Monotone (fun y : ℝ ↦ a * y + c) := fun _ _ h ↦
    add_le_add_left (mul_le_mul_of_nonneg_left h ha) _
  exact (mono.map_limsup_of_continuousAt p (by fun_prop)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n ↦ (abs_le.mp (hb n)).2))
    (isCoboundedUnder_le_of_le atTop fun n ↦ (abs_le.mp (hb n)).1)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Squared radius on a ray bounds the upper limiting projection at finite distance.**
In a real inner product space, suppose $\|u_n-x\|\le M$. Put $L=\limsup_n\langle v,u_n-x\rangle$.
For $t>0$, subtract $t^2\|v\|^2$ from the profile at $x-tv$. The result is between $2tL$ and
$2tL+M^2$. Thus dividing by $2t$ recovers $L$ with error at most $M^2/(2t)$, even when the
scalar projections have no limit.

Source: proved here. -/
theorem ray_bounds {u : ℕ → E} {x : E} {M : ℝ} (hb : ∀ n, ‖u n - x‖ ≤ M) (v : E)
    {t : ℝ} (ht : 0 < t) :
    let L := limsup (fun n ↦ ⟪v, u n - x⟫) atTop
    2 * t * L ≤ profile u (x - t • v) - t ^ 2 * ‖v‖ ^ 2 ∧
      profile u (x - t • v) - t ^ 2 * ‖v‖ ^ 2 ≤ 2 * t * L + M ^ 2 := by
  let p (n : ℕ) := ⟪v, u n - x⟫
  let C := t ^ 2 * ‖v‖ ^ 2
  have bp (n : ℕ) : |p n| ≤ ‖v‖ * M :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have a : 0 ≤ 2 * t := by positivity
  have sqbd (n : ℕ) := (sq_le_sq₀ (norm_nonneg _) hm).mpr (hb n)
  have expn (n : ℕ) : ‖u n - (x - t • v)‖ ^ 2 = ‖u n - x‖ ^ 2 + 2*t*p n + C := by
    rw [show u n - (x - t • v) = (u n - x) + t • v by abel, norm_add_sq_real,
      real_inner_smul_right, real_inner_comm v (u n - x), norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [p, C]; ring
  have up (c : ℝ) : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ 2*t*p n + c) :=
    isBoundedUnder_of_eventually_le <| Eventually.of_forall fun n ↦
      add_le_add_left (mul_le_mul_of_nonneg_left (abs_le.mp (bp n)).2 a) c
  have low (c : ℝ) : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ 2*t*p n + c) :=
    isCoboundedUnder_le_of_le atTop fun n ↦
      add_le_add_left (mul_le_mul_of_nonneg_left (abs_le.mp (bp n)).1 a) c
  have h1 (n : ℕ) : 2*t*p n + C ≤ ‖u n - (x - t • v)‖ ^ 2 := by
    rw [expn]; linarith [sq_nonneg ‖u n - x‖]
  have h2 (n : ℕ) : ‖u n - (x - t • v)‖ ^ 2 ≤ 2*t*p n + (C + M^2) := by
    rw [expn]; linarith [sqbd n]
  have bd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n - (x - t • v)‖ ^ 2) :=
    isBoundedUnder_of_eventually_le <| Eventually.of_forall fun n ↦ (h2 n).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (abs_le.mp (bp n)).2 a) _)
  have lhs := limsup_le_limsup (Eventually.of_forall h1) (low C) bd
  have rhs := limsup_le_limsup (Eventually.of_forall h2)
    (isCoboundedUnder_le_of_le atTop fun n ↦ sq_nonneg ‖u n - (x - t • v)‖) (up _)
  rw [affine_limsup bp a] at lhs rhs
  change 2*t*limsup p atTop ≤ profile u (x - t • v) - C ∧ _
  unfold profile; dsimp only [C, p] at *; constructor <;> linarith

private lemma from_weak {u : ℕ → E} {x : E} {M : ℝ} (hb : ∀ n, ‖u n‖ ≤ M)
    (h : ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x))) (z : E) :
    profile u z = profile u x + ‖z - x‖ ^ 2 := by
  let a (n : ℕ) := ‖u n - x‖ ^ 2
  let b (n : ℕ) := ‖z - x‖ ^ 2 - 2 * ⟪z - x, u n - x⟫
  have h0 := (h (innerSL ℝ (z - x))).sub_const (⟪z - x, x⟫)
  have hz : Tendsto (fun n ↦ ⟪z - x, u n - x⟫) atTop (𝓝 0) := by
    simpa only [innerSL_apply_apply, sub_self, inner_sub_right] using h0
  have hlim : Tendsto b atTop (𝓝 (‖z - x‖ ^ 2)) := by
    simpa only [b, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := ‖z - x‖ ^ 2)).sub (hz.const_mul 2)
  have nonneg (n : ℕ) : 0 ≤ a n := sq_nonneg _
  have lo := isBoundedUnder_of_eventually_ge (f := atTop) (Eventually.of_forall nonneg)
  have bound (n : ℕ) : a n ≤ (M + ‖x‖)^2 := by
    have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hM (norm_nonneg _))).mpr
    exact (norm_sub_le ..).trans (add_le_add_left (hb n) _)
  have up := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall bound)
  have expand (n : ℕ) : ‖u n - z‖ ^ 2 = (a + b) n := by
    rw [show u n - z = (u n - x) - (z - x) by abel, norm_sub_sq_real, real_inner_comm (z - x)]
    dsimp [a, b]; ring
  change limsup _ atTop = limsup a atTop + _
  rw [limsup_congr (Eventually.of_forall expand)]
  have h1 := le_limsup_add up lo.isCoboundedUnder_le hlim.isBoundedUnder_le hlim.isBoundedUnder_ge
  have h2 := limsup_add_le lo up hlim.isBoundedUnder_ge.isCoboundedUnder_le hlim.isBoundedUnder_le
  rw [hlim.liminf_eq] at h1; rw [hlim.limsup_eq] at h2; exact le_antisymm h2 h1

/-- **Weak convergence is equivalent to one Pythagorean squared radius profile.**
For a norm-bounded sequence in a real Hilbert space, convergence of every continuous linear
functional to its value at $x$ is equivalent to $R(z)=R(x)+\|z-x\|^2$ for every $z$, where
$R$ is the limsup squared distance profile of the original sequence. The value $R(x)$ need
not be zero.

Source: proved here. -/
theorem weak_iff_profile [CompleteSpace E] {u : ℕ → E} {M : ℝ} (hb : ∀ n, ‖u n‖ ≤ M) (x : E) :
    (∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x))) ↔
      ∀ z, profile u z = profile u x + ‖z - x‖ ^ 2 := by
  refine ⟨fun h ↦ from_weak hb h, ?_⟩; intro shape
  have D (n : ℕ) : ‖u n - x‖ ≤ M + ‖x‖ := (norm_sub_le ..).trans (add_le_add_left (hb n) _)
  let p (v : E) (n : ℕ) := ⟪v, u n - x⟫
  have upper (v : E) : limsup (p v) atTop ≤ 0 := by
    by_contra! pos
    let L := limsup (p v) atTop
    obtain ⟨n, hn⟩ := exists_nat_gt (profile u x / (2 * L))
    let t := (n : ℝ) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have big : profile u x < t * (2 * L) := (div_lt_iff₀ (by dsimp [L]; positivity)).mp
      (by dsimp [t]; linarith)
    have lower := (ray_bounds D v ht).1
    rw [shape, show x - t • v - x = -(t • v) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le] at lower
    change 2*t*L ≤ _ at lower; nlinarith
  have ev (v : E) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, p v n < ε :=
    eventually_lt_of_limsup_lt ((upper v).trans_lt hε) (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n ↦ (le_abs_self _).trans ((abs_real_inner_le_norm v _).trans
        (mul_le_mul_of_nonneg_left (D n) (norm_nonneg v)))))
  intro f; let v := (InnerProductSpace.toDual ℝ E).symm f
  have hz : Tendsto (p v) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr; intro ε hε
    filter_upwards [ev v hε, ev (-v) hε] with n hn hp
    change |p v n - 0| < ε; rw [sub_zero]; apply abs_lt.mpr
    have neg : p (-v) n = -(p v n) := inner_neg_left ..
    rw [neg] at hp; exact ⟨by linarith, hn⟩
  have ha := hz.add_const (f x); rw [zero_add] at ha
  apply ha.congr; intro n; dsimp only [v, p]; rw [InnerProductSpace.toDual_symm_apply, map_sub]
  abel

open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted in
/-- **A point is a weak limit exactly when it minimizes every subsequence's squared radius.**
For a norm-bounded sequence in a real Hilbert space, $x$ is its weak limit if and only if
$x$ minimizes the limsup of squared distances along each strictly increasing subsequence.
The competitors are all points of the space. No uniqueness hypothesis on those minima is
required.

Source: proved here. -/
theorem weak_iff_minimizes_subsequences [CompleteSpace E] {u : ℕ → E} {M : ℝ}
    (hb : ∀ n, ‖u n‖ ≤ M) (x : E) :
    (∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x))) ↔
      ∀ k : ℕ → ℕ, StrictMono k → ∀ z, profile (u ∘ k) x ≤ profile (u ∘ k) z := by
  constructor
  · intro h k hk z
    have eq := from_weak (fun n ↦ hb (k n)) (fun f ↦ (h f).comp hk.tendsto_atTop) z
    change profile (u ∘ k) z = profile (u ∘ k) x + ‖z - x‖ ^ 2 at eq
    linarith [sq_nonneg ‖z - x‖]
  · intro H f; by_contra hn
    obtain ⟨s, hs, often⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
    obtain ⟨k, hk, bad⟩ := extraction_of_frequently_atTop often
    obtain ⟨l, hl, y, hy⟩ := exists_subseq_tendsto_real_dual_of_norm_le (fun n ↦ hb (k n))
    have eq := from_weak (fun n ↦ hb (k (l n))) hy x
    have small := H (k ∘ l) (hk.comp hl) y
    change profile (u ∘ (k ∘ l)) x = profile (u ∘ (k ∘ l)) y + ‖x - y‖ ^ 2 at eq
    have z : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
    have xy := sub_eq_zero.mp (norm_eq_zero.mp z); subst y
    obtain ⟨n, hn⟩ := ((hy f).eventually hs).exists
    exact bad (l n) hn

end MathlibExt.HilbertRadius
