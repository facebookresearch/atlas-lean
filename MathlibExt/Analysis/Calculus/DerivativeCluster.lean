/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Sequences

/-!
# Derivative values at nearby points

Mean value points along shrinking secants recover a derivative, including the one-sided derivative
at an endpoint. Continuity of the derivative is not needed.
-/

public section

open Set Filter Topology

namespace Real

/-- **Recovering a derivative using prescribed shrinking secants.**
Suppose $f$ is differentiable on a closed real interval $[a,b]$, $c\in[a,b]$, and $u_n\to c$
with $u_n\in[a,b]$ and $u_n\ne c$ for every $n$. There are $v_n\in(a,b)$ different from $c$
with $|v_n-c|\le |u_n-c|$ and $f'(v_n)=(f(u_n)-f(c))/(u_n-c)$. These derivative values tend
to the derivative relative to $[a,b]$ at $c$, one-sided at an endpoint.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.4 (posed as an exercise), p. 169, asks for a sequence recovering the derivative; this
prescribed-secant version is derived here. -/
theorem exists_seq_deriv_eq_slope_tendsto {a b c : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Icc a b)) (hc : c ∈ Icc a b)
    (z : ℕ → ℝ) (hz : ∀ n, z n ∈ Icc a b ∧ z n ≠ c) (ht : Tendsto z atTop (𝓝 c)) :
    ∃ v : ℕ → ℝ, (∀ n, v n ∈ Ioo a b ∧ v n ≠ c ∧ |v n - c| ≤ |z n - c| ∧
      deriv f (v n) = slope f c (z n)) ∧
      Tendsto (fun n => deriv f (v n)) atTop (𝓝 (derivWithin f (Icc a b) c)) := by
  have choosePoint (n : ℕ) : ∃ y ∈ Ioo a b, y ≠ c ∧ |y - c| ≤ |z n - c| ∧
      deriv f y = slope f c (z n) := by
    obtain ⟨hzI, hne⟩ := hz n
    rcases lt_or_gt_of_ne hne with hleft | hright
    · have hsub := Icc_subset_Icc hzI.1 hc.2
      obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f hleft (hf.continuousOn.mono hsub)
        (hf.mono (Ioo_subset_Icc_self.trans hsub))
      refine ⟨y, ⟨hzI.1.trans_lt hy.1, hy.2.trans_le hc.2⟩, hy.2.ne, ?_, ?_⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hy.2.le), abs_of_nonpos (sub_nonpos.mpr hleft.le)]
        linarith [hy.1]
      · rw [slope_comm, slope_def_field]; exact he
    · have hsub := Icc_subset_Icc hc.1 hzI.2
      obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope f hright (hf.continuousOn.mono hsub)
        (hf.mono (Ioo_subset_Icc_self.trans hsub))
      refine ⟨y, ⟨hc.1.trans_lt hy.1, hy.2.trans_le hzI.2⟩, hy.1.ne', ?_, ?_⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le), abs_of_nonneg (sub_nonneg.mpr hright.le)]
        linarith [hy.2]
      · rw [slope_def_field]; exact he
  choose v hI hne hbound he using choosePoint
  refine ⟨v, fun n => ⟨hI n, hne n, hbound n, he n⟩, ?_⟩
  have ht' : Tendsto z atTop (𝓝[Icc a b \ {c}] c) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall (fun n => ⟨(hz n).1, (hz n).2⟩)⟩
  exact ((hasDerivWithinAt_iff_tendsto_slope.mp (hf c hc).hasDerivWithinAt).comp ht').congr
    (fun n => (he n).symm)

/-- **A derivative is a limit of derivatives at nearby distinct points.**
Let $a<b$, let $f$ be differentiable relative to $[a,b]$, and let $c\in[a,b]$. There is a sequence
$x_n\in(a,b)$ with $x_n\ne c$, $x_n\to c$, and $f'(x_n)\to f'(c)$, where the derivative at $c$
is taken within the closed interval.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2, Exercise 4.2.4, p. 169; the additional
requirement that all approximating points be interior is derived here. -/
theorem exists_seq_tendsto_derivWithin_Icc {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Icc a b)) (hc : c ∈ Icc a b) :
    ∃ v : ℕ → ℝ, (∀ n, v n ∈ Ioo a b ∧ v n ≠ c) ∧ Tendsto v atTop (𝓝 c) ∧
      Tendsto (fun n => deriv f (v n)) atTop (𝓝 (derivWithin f (Icc a b) c)) := by
  have hcl : c ∈ closure (Icc a b \ {c}) := by
    rcases lt_or_eq_of_le hc.2 with hcb | rfl
    · have hsub : Ioo c b ⊆ Icc a b \ {c} := fun _ hy => ⟨⟨hc.1.trans hy.1.le, hy.2.le⟩, hy.1.ne'⟩
      apply closure_mono hsub
      simp [closure_Ioo hcb.ne, hcb.le]
    · have hsub : Ioo a c ⊆ Icc a c \ {c} := fun _ hy => ⟨Ioo_subset_Icc_self hy, hy.2.ne⟩
      apply closure_mono hsub
      simp [closure_Ioo hab.ne, hab.le]
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp hcl
  obtain ⟨v, hv, hd⟩ := exists_seq_deriv_eq_slope_tendsto hf hc z (fun n => hz n) ht
  refine ⟨v, fun n => ⟨(hv n).1, (hv n).2.1⟩, tendsto_iff_dist_tendsto_zero.mpr ?_, hd⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [Real.dist_eq] using
    (hv n).2.2.1) (tendsto_iff_dist_tendsto_zero.mp ht)

/-- **The derivative value belongs to the closure of nearby interior derivative values.**
Suppose $a<b$, $f$ is differentiable on $[a,b]$ and $c\in[a,b]$. The relative derivative at
$c$ belongs to the closure of $\{f'(x):a<x<b,\ x\ne c\}$, including when $c=a$ or $c=b$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.4 (posed as an exercise), p. 169, asks for points other than $c$ approaching $c$
with derivative values tending to $f'(c)$. The closure formulation is derived here. -/
theorem derivWithin_mem_closure_image_deriv {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Icc a b)) (hc : c ∈ Icc a b) :
    derivWithin f (Icc a b) c ∈ closure (deriv f '' (Ioo a b \ {c})) := by
  obtain ⟨v, hv, _, hd⟩ := exists_seq_tendsto_derivWithin_Icc hab hf hc
  exact mem_closure_of_tendsto hd (Eventually.of_forall fun n => ⟨v n, hv n, rfl⟩)

end Real
