/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalTorus.Box
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Tactic

/-!
# Local connectedness distinguishes a dense winding from the real line
-/

public noncomputable section
open Set Function Topology
namespace Topology.IrrationalTorus

local notation "Strip" c:arg => Ioo (c : ℝ) ((c : ℝ) + 1)

lemma half_missing {a : ℝ} (ha : Irrational a) : turn (1/2) ∉ transverse a := by
  rintro ⟨n,h⟩; change n • turn a = turn (1/2) at h; rw [← turn_int_mul] at h
  obtain ⟨m,hm⟩ := equal_turn.mp h
  by_cases z : n = 0
  · subst n; simp only [Int.cast_zero,mul_zero,zero_sub] at hm
    have k : 2*m = -1 := by exact_mod_cast (show 2*(m:ℝ) = -1 by linarith)
    omega
  · apply (irrational_iff_ne_rational a).mp ha (2*m+1) (2*n) (by omega)
    apply (eq_div_iff (by exact_mod_cast (show 2*n ≠ 0 by omega))).mpr
    push_cast; linarith

lemma transverse_countable (a : ℝ) : (transverse a : Set UnitAddCircle).Countable :=
  countable_range (fun n : ℤ => n • turn a)

lemma transverse_total (a : ℝ) : TotallyDisconnectedSpace (transverse a) :=
  totallyDisconnectedSpace_subtype_iff.mpr (transverse_countable a).isTotallyDisconnected

lemma not_discrete {a : ℝ} (ha : Irrational a) : ¬ DiscreteTopology (transverse a) := by
  intro d; have hd : Dense (transverse a : Set UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa)
  have cl : IsClosed (transverse a : Set UnitAddCircle) := AddSubgroup.isClosed_of_discreteTopology
  have h := hd (turn (1/2)); rw [cl.closure_eq] at h; exact half_missing ha h

lemma component_slice (a c : ℝ) (u : Strip c) (v : transverse a) :
    connectedComponent (u,v) = univ ×ˢ {v} := by
  have : PreconnectedSpace (Strip c) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have := transverse_total a
  rw [connectedComponent_prod,connectedComponent_eq_singleton v,
    PreconnectedSpace.connectedComponent_eq_univ u]

lemma box_open (a c : ℝ) : IsOpenEmbedding (Subtype.val : Box a c → leaf a) :=
  IsOpen.isOpenEmbedding_subtypeVal
    (isClosed_singleton.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val))

/-- **An irrational torus winding is path connected but not locally connected.**
The range of $t\mapsto([t],[at])$ for irrational $a$ is path connected in the subspace
topology of the two-torus, but not locally connected in that topology.

Source: Derived for the example requested in the problem posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.3x, printed p. 158;
29.1x(6), p. 157 gives the flow formula. -/
theorem leaf_topology {a : ℝ} (ha : Irrational a) : PathConnectedSpace (leaf a) ∧
    ¬ LocallyConnectedSpace (leaf a) := by
  constructor
  · exact (winding a).rangeRestrict_surjective.pathConnectedSpace ((cont_winding a).subtype_mk _)
  · intro lc; have := (box_open a 0).locallyConnectedSpace
    have := (flow_box a 0).symm.locallyConnectedSpace
    let s : Strip 0 := ⟨1/2,by norm_num⟩
    have op := isOpen_connectedComponent (x := (s,(0 : transverse a)))
    rw [component_slice] at op
    have q : IsOpen ({0} : Set (transverse a)) := by
      simpa using op.preimage ((continuous_const (y := s)).prodMk continuous_id)
    exact not_discrete ha (discreteTopology_iff_isOpen_singleton_zero.mpr q)

end Topology.IrrationalTorus
