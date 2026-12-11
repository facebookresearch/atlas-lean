/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Uniform subsequences of periodic functions on the line

A common positive period allows uniform convergence on a single period interval to control the
whole noncompact domain. For extraction of a subsequence, the restrictions to a closed period
interval form a relatively compact family by Arzelà–Ascoli.
-/

public section

open Function Set Filter Topology Metric
open scoped BoundedContinuousFunction

namespace Real

variable {Y : Type*} [MetricSpace Y]

omit [MetricSpace Y] in
private theorem at_rep {T : ℝ} (hT : 0 < T) {f : ℝ → Y} (hp : Periodic f T) (x : ℝ) :
    f (toIcoMod hT 0 x) = f x := by
  have h := hp.zsmul (toIcoDiv hT 0 x) (toIcoMod hT 0 x)
  rw [toIcoMod_add_toIcoDiv_zsmul] at h
  exact h.symm

/-- **Uniform convergence of periodic functions is detected on a single period.**
Suppose $T>0$ and all maps $F_n:\mathbb R\to Y$ and $g:\mathbb R\to Y$ into a metric space
are $T$-periodic. Then $F_n\to g$ uniformly on the real line if and only if it does so on
$[0,T)$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.8 (posed as an exercise), p. 177, asks for a uniformly convergent subsequence on the
line. This criterion for any positive period is derived here. -/
theorem tendstoUniformly_periodic_iff_on_Ico {T : ℝ} (hT : 0 < T) {F : ℕ → ℝ → Y} {g : ℝ → Y}
    (hF : ∀ n, Periodic (F n) T) (hg : Periodic g T) :
    TendstoUniformly F g atTop ↔ TendstoUniformlyOn F g atTop (Ico 0 T) := by
  refine ⟨fun h => h.tendstoUniformlyOn, fun h => Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn x
  simpa only [at_rep hT hg, at_rep hT (hF n)] using hn _ (toIcoMod_mem_Ico' hT x)

/-- **A common period and compact range give a uniform subsequence on the line.**
Let $F_n:\mathbb R\to Y$ be uniformly equicontinuous maps into a metric space, with common
period $T>0$. If all values on $[0,T]$ lie in one compact subset of $Y$, some subsequence
converges uniformly on the whole line to a continuous $T$-periodic map.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6,
Exercise 11.6.8 (posed as an exercise), p. 177, treats bounded real functions of period $2\pi$;
the compact-range metric target and the assertions about the limit are derived here. -/
theorem exists_uniform_subsequence_of_periodic_compact_range {T : ℝ} (hT : 0 < T)
    (F : ℕ → ℝ → Y) (hF : ∀ n, Periodic (F n) T) (he : UniformEquicontinuous F)
    {K : Set Y} (hK : IsCompact K) (hb : ∀ n x, x ∈ Icc 0 T → F n x ∈ K) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → Y), StrictMono φ ∧ Continuous g ∧ Periodic g T ∧
      TendstoUniformly (fun n => F (φ n)) g atTop := by
  let I := Icc 0 T
  let B (n : ℕ) : I →ᵇ Y := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => F n x, (he.uniformContinuous n).continuous.comp continuous_subtype_val⟩
  have heB : Equicontinuous (fun f : range B => (f.1 : I → Y)) := by
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hm⟩ := Metric.uniformEquicontinuous_iff.mp he ε hε
    refine ⟨δ, hδ, fun x y hxy f => ?_⟩
    obtain ⟨n, hn⟩ := f.2
    rw [← hn]
    exact hm x y hxy n
  have hc := BoundedContinuousFunction.arzela_ascoli K hK (range B)
    (fun f x ⟨n, hn⟩ => hn ▸ hb n x x.2) heB
  obtain ⟨L, _, φ, hφ, ht⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let rep (x : ℝ) : I := ⟨toIcoMod hT 0 x, Ico_subset_Icc_self (toIcoMod_mem_Ico' hT x)⟩
  let g (x : ℝ) := L (rep x)
  have hper : Periodic g T := fun x => congrArg L (Subtype.ext (toIcoMod_periodic hT 0 x))
  have hunif : TendstoUniformly (fun n => F (φ n)) g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hu := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with n hn x
    have h := hn (rep x)
    change dist (g x) (F (φ n) (toIcoMod hT 0 x)) < ε at h
    rwa [at_rep hT (hF _)] at h
  exact ⟨φ, g, hφ, hunif.continuous (Eventually.of_forall fun n =>
    (he.uniformContinuous (φ n)).continuous).frequently, hper, hunif⟩

/-- **Arzelà–Ascoli for real functions of period two pi.**
Every uniformly bounded, uniformly equicontinuous sequence of $2\pi$-periodic real functions on
$\mathbb R$ has a subsequence that converges uniformly on $\mathbb R$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.6, Exercise 11.6.8, p. 177. -/
theorem exists_uniform_subsequence_of_two_pi_periodic (F : ℕ → ℝ → ℝ)
    (hp : ∀ n, Periodic (F n) (2 * π)) (he : UniformEquicontinuous F)
    (hb : ∃ B : ℝ, ∀ n x, |F n x| ≤ B) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ TendstoUniformly (fun n => F (φ n)) g atTop := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨φ, g, hφ, _, _, h⟩ := exists_uniform_subsequence_of_periodic_compact_range
    (mul_pos (by norm_num) pi_pos) F hp he (isCompact_Icc (a := -B) (b := B))
    (fun n x _ => abs_le.mp (hB n x))
  exact ⟨φ, g, hφ, h⟩

end Real
