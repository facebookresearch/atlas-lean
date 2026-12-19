/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.IntervalCompactness.Interpolation
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-!
# The pointwise closure inside the full interval cube
-/

public noncomputable section
open Set Filter Topology Function
open scoped unitInterval
namespace ContinuousMap.IntervalCompactness
variable {X : Type*} [TopologicalSpace X]

private lemma equal_at {x y : X} (e : stoneCechUnit x = stoneCechUnit y) :
    closure {g : X → I | Continuous g} ⊆ {g | g x = g y} :=
  (isClosed_eq (continuous_apply x) (continuous_apply y)).closure_subset_iff.mpr
    fun _ hg => eq_if_stoneCechUnit_eq hg e

/-- **The pointwise closure of the continuous interval maps in the full function cube.**
For any space $X$, a function $v:X\to[0,1]$ belongs to the pointwise closure of the continuous
maps exactly when $v$ is constant on each fiber of the canonical map $X\to\beta X$.

Source: Pointwise noncompactness for interval self-maps is posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, Problem 25.11x, printed p. 136. The compact-open part is asked as a question. The
result here for general domains is derived. -/
theorem closure_iff (v : X → I) : v ∈ closure {g : X → I | Continuous g} ↔
    FactorsThrough v stoneCechUnit := by
  constructor
  · intro h x y e; exact equal_at e h
  · intro hv; rw [mem_closure_iff_nhds]; intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨F,A,hA,sub⟩ := hU
    obtain ⟨g,hg⟩ := (interpolate F v).mpr fun _ _ _ _ e => hv e
    refine ⟨g,sub (fun x hx => ?_),g.continuous⟩
    rw [hg hx]; exact mem_of_mem_nhds (hA x)

lemma dense_iff_injective : Dense {g : X → I | Continuous g} ↔
    Injective (stoneCechUnit : X → StoneCech X) := by
  classical
  constructor
  · intro h x y e; let f (z : X) : I := if z = x then 1 else 0
    have hxy : f x = f y := (closure_iff f).mp (h f) e
    by_contra hn; simp [f, Ne.symm hn] at hxy
  · intro h v; exact (closure_iff v).mpr fun _ _ e => congrArg v (h e)

lemma dense_of_t35 [T35Space X] : Dense {g : X → I | Continuous g} :=
  dense_iff_injective.mpr injective_stoneCechUnit_of_t35Space

private lemma test_preimage (x : X) :
    ∃ v : X → I, FactorsThrough v stoneCechUnit ∧ v ⁻¹' Set.Ioi (0 : I) =
      stoneCechUnit ⁻¹' {stoneCechUnit x} := by
  classical
  let v (z : X) : I := if stoneCechUnit z = stoneCechUnit x then 1 else 0
  refine ⟨v,fun _ _ e => by simp [v,e],?_⟩
  ext y; by_cases e : stoneCechUnit y = stoneCechUnit x <;> simp [v,e]

lemma closed_iff : IsClosed {g : X → I | Continuous g} ↔
    IsLocallyConstant (stoneCechUnit : X → StoneCech X) := by
  constructor
  · intro h; apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr; intro x
    obtain ⟨v,hv,e⟩ := test_preimage x
    have hc := (closure_iff v).mpr hv; rw [h.closure_eq] at hc
    exact e ▸ isOpen_Ioi.preimage (show Continuous v from hc)
  · intro h; apply closure_subset_iff_isClosed.mp; intro v hv
    let g := Function.extend stoneCechUnit v (fun _ : StoneCech X => (0 : I))
    have e : g ∘ stoneCechUnit = v := ((closure_iff v).mp hv).extend_comp _
    exact e ▸ (h.comp g).continuous

end ContinuousMap.IntervalCompactness
