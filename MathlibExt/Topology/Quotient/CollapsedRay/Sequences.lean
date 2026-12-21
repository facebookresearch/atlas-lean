/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.CollapsedRay.Collars
import MathlibExt.Topology.Maps.CollapsedAxes
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Sequence convergence at the ray quotient's tip
-/

public noncomputable section
open Set Filter Metric Complex Topology
namespace Topology.CollapsedPlaneRay

lemma point_closed : IsClosedMap point :=
  isClosedMap_of_quotient_single_collapsed_class point point_quotient axis point_eq
    (isClosed_eq (continuous_im.comp continuous_subtype_val) continuous_const)

private lemma not_escape (p : ℕ → half) (inside : ∀ n, 0 < (p n).val.im)
    (esc : Tendsto (fun n => |(p n).val.re|) atTop atTop) :
    ¬ Tendsto (point ∘ p) atTop (𝓝 tip) := by
  have cl : IsClosed (range p) := by
    apply isClosed_range_of_not_tendsto; intro a φ mono lim
    have cont : Continuous (fun w : half => |w.val.re|) :=
      (continuous_re.comp continuous_subtype_val).abs
    exact not_tendsto_atTop_of_tendsto_nhds (cont.continuousAt.tendsto.comp lim)
      (esc.comp mono.tendsto_atTop)
  have avoid : tip ∉ point '' range p := by
    rintro ⟨_,⟨n,rfl⟩,eq⟩; exact (inside n).ne' ((point_eq_tip _).mp eq)
  intro h
  obtain ⟨n,bad⟩ := (h.eventually_mem ((point_closed _ cl).isOpen_compl.mem_nhds avoid)).exists
  exact bad ⟨p n, mem_range_self _, rfl⟩

/-- **Interior lifts converge to the tip iff heights vanish and real parts are bounded.**
For points $x_n+iy_n$ with $y_n>0$, their classes in the ray quotient under the half-plane
model converge to the tip exactly when $y_n\to0$ and the real numbers $|x_n|$ are bounded.
The horizontal coordinates need not converge. Actual boundary representatives are excluded.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
which asks about a homeomorphism with the open disk plus one boundary point. -/
theorem sequence_iff (p : ℕ → half) (inside : ∀ n, 0 < (p n).val.im) :
    Tendsto (point ∘ p) atTop (𝓝 tip) ↔
      Tendsto (fun n => (p n).val.im) atTop (𝓝 0) ∧ ∃ R : ℝ, ∀ n, |(p n).val.re| ≤ R := by
  constructor
  · intro h; constructor
    · apply Metric.tendsto_nhds.mpr; intro ε he
      have ev := h.eventually_mem (collar_nhds (f := ContinuousMap.const ℝ ε) (fun _ => he))
      filter_upwards [ev] with n hn
      have lt := (mem_collar (f := ContinuousMap.const ℝ ε) (fun _ => he) (p n)).mp hn
      simpa [Real.dist_eq, abs_of_pos (inside n)] using lt
    · by_contra no
      have choose_index (n : ℕ) : ∃ k ≥ n, (n : ℝ) < |(p k).val.re| := by
        by_contra! bounded
        have ev : ∀ᶠ k in atTop, |(p k).val.re| ≤ (n : ℝ) := eventually_atTop.mpr ⟨n,bounded⟩
        obtain ⟨R,hR⟩ := (isBoundedUnder_of_eventually_le ev).bddAbove_range
        exact no ⟨R,fun k => hR (mem_range_self k)⟩
      choose k ge large using choose_index
      have kt : Tendsto k atTop atTop := tendsto_atTop_mono ge tendsto_id
      have esc : Tendsto (fun n => |(p (k n)).val.re|) atTop atTop :=
        tendsto_atTop_mono (fun n => (large n).le) tendsto_natCast_atTop_atTop
      exact not_escape (p ∘ k) (fun n => inside _) esc (h.comp kt)
  · rintro ⟨h,R,hR⟩; apply collar_basis.tendsto_right_iff.mpr; intro f pos
    have rpos : 0 ≤ R := (abs_nonneg _).trans (hR 0)
    obtain ⟨a,_,least⟩ := isCompact_Icc.exists_isMinOn (f := f) (show (Icc (-R) R).Nonempty from
      ⟨0,by constructor <;> linarith⟩) f.continuous.continuousOn
    filter_upwards [h.eventually_lt_const (pos a)] with n hn
    exact (mem_collar pos _).mpr (hn.trans_le (least (abs_le.mp (hR n))))

end Topology.CollapsedPlaneRay
