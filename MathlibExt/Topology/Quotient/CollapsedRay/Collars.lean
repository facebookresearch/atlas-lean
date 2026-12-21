/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.CollapsedRay.Model
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# Variable-width collars of the collapsed boundary
-/

public noncomputable section
open Set Filter Metric Complex Topology
namespace Topology.CollapsedPlaneRay

/-- **Collar below a graph.** The image under `point` of the points $p\in$ `half` with
$\operatorname{Im} p<f(\operatorname{Re} p)$. -/
@[expose]
def collar (f : C(ℝ, ℝ)) : Set (Quotient (identify ray)) :=
  point '' {p : half | p.val.im < f p.val.re}

lemma mem_collar {f : C(ℝ, ℝ)} (pos : ∀ x, 0 < f x) (p : half) :
    point p ∈ collar f ↔ p.val.im < f p.val.re := by
  constructor
  · rintro ⟨q,hq,eq⟩; rcases (point_eq q p).mp eq with rfl | ⟨_,hp⟩
    · exact hq
    · change p.val.im = 0 at hp; rw [hp]; exact pos _
  · intro h; exact ⟨p,h,rfl⟩

lemma collar_open {f : C(ℝ, ℝ)} (pos : ∀ x, 0 < f x) : IsOpen (collar f) := by
  rw [point_quotient.isOpen_preimage.symm]
  have eq : point ⁻¹' collar f = {p : half | p.val.im < f p.val.re} := Set.ext (mem_collar pos)
  rw [eq]; exact isOpen_lt (continuous_im.comp continuous_subtype_val)
    (f.continuous.comp (continuous_re.comp continuous_subtype_val))

lemma collar_nhds {f : C(ℝ, ℝ)} (pos : ∀ x, 0 < f x) : collar f ∈ 𝓝 tip :=
  (collar_open pos).mem_nhds ((mem_collar pos _).mpr (pos 0))

/-- **Continuously varying vertical collars form a neighborhood basis at the collapsed ray.**
In the half-plane coordinates for the ray quotient, a set is a neighborhood of the collapsed
point exactly when it contains a collar $0\le y<f(x)$ for some strictly positive continuous
function $f:\mathbb R\to\mathbb R$. No positive uniform lower bound on $f$ is required.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
which asks whether the plane with a ray collapsed is homeomorphic to the open disk together with one
boundary point. -/
theorem collar_basis : (𝓝 tip).HasBasis (fun f : C(ℝ, ℝ) => ∀ x, 0 < f x) collar := by
  constructor; intro U; constructor
  · intro h; obtain ⟨O,sub,op,ht⟩ := mem_nhds_iff.mp h
    let K := (point ⁻¹' O)ᶜ
    by_cases ne : K.Nonempty
    · let f : C(ℝ, ℝ) := ⟨fun x => infDist (foot x) K, (continuous_infDist_pt K).comp (by
        apply Continuous.subtype_mk; exact continuous_ofReal)⟩
      have pos (x : ℝ) : 0 < f x := by
        apply ((op.preimage point_quotient.continuous).isClosed_compl.notMem_iff_infDist_pos ne).mp
        have eq : point (foot x) = tip := (point_eq_tip _).mpr rfl
        exact fun k => k (show point (foot x) ∈ O from eq.symm ▸ ht)
      refine ⟨f,pos,?_⟩; rintro _ ⟨p,hp,rfl⟩; apply sub
      by_contra bad; have le := infDist_le_dist_of_mem (x := foot p.val.re) (show p ∈ K from bad)
      have hdist : dist (foot p.val.re) p = p.val.im := by
        change dist (p.val.re : ℂ) p.val = _
        rw [Complex.dist_of_re_eq (z := (p.val.re : ℂ)) (w := p.val) rfl, Real.dist_eq]
        simp [abs_of_nonneg (show 0 ≤ p.val.im from p.property)]
      rw [hdist] at le; exact (show p.val.im < f p.val.re from hp).not_ge le
    · use ContinuousMap.const ℝ 1, fun _ => zero_lt_one
      rintro _ ⟨p,_,rfl⟩; exact sub (by by_contra bad; exact ne ⟨p,bad⟩)
  · rintro ⟨f,hf,sub⟩; exact mem_of_superset (collar_nhds hf) sub

end Topology.CollapsedPlaneRay
