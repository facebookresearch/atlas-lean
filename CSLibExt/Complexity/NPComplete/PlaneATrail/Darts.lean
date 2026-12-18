/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecision
public import MathlibExt.Combinatorics.FourRegularMap.Tait
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The four-regular map of a plane turning-cost instance

A plane instance `(I, R)` whose edges are valid and whose cyclic orders `R` form a four-regular
rotation system determines a four-regular map on the vertices `Fin n`: the dart `(v, j)` is the
`j`-th edge in the cyclic order around `v`, and the edge involution sends it to the same edge seen
from its other endpoint. This file builds that map (`toMap`), shows that the instance's dart
encoding `2k + s` and face successor `faceStep` correspond to the darts and the face permutation of
the map, so that the instance's face count `numFaces` is the number of faces of the map, and that
the map is connected when the underlying graph of the instance is.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace PlaneTurningCostInstance

open MetaMathlibExt.FourRegularMap Equiv Equiv.Perm

variable (i : PlaneTurningCostInstance)

/-- **Valid plane instance.** An instance of the plane A-trail turning-cost problem is valid when
its edges are valid (`EdgesValid`), its cyclic orders form a rotation system
(`IsRotationSystem`), and it is four-regular (`IsFourRegular`).

Source: introduced here. -/
structure Valid : Prop where
  edgesValid : i.1.EdgesValid
  rotSys : i.IsRotationSystem
  four : i.IsFourRegular

/- The edge of the dart `(v, j)`: the `j`-th entry of the cyclic order at `v`. -/
def dartEdge (v : ℕ) (j : ZMod 4) : ℕ := (i.rotation v).getD j.val 0

/- The other endpoint of edge `k` seen from `v`. -/
def other (v k : ℕ) : ℕ := if (i.edge k).1 = v then (i.edge k).2 else (i.edge k).1

/- The instance's encoding `2k + s` of the dart `(v, j)`: edge `k` seen from its first endpoint
when `s = 0` and from its second when `s = 1`. -/
def dartNat (d : Fin i.1.1 × ZMod 4) : ℕ :=
  2 * i.dartEdge d.1 d.2 + if (i.edge (i.dartEdge d.1 d.2)).1 = d.1 then 0 else 1

theorem tail_endpoint (x : ℕ) :
    (i.edge (x / 2)).1 = i.tail x ∨ (i.edge (x / 2)).2 = i.tail x := by
  unfold tail; split_ifs <;> simp

variable {i}

namespace Valid

variable (hi : i.Valid)
include hi

theorem length_rotation {v : ℕ} (hv : v < i.1.1) : (i.rotation v).length = 4 :=
  hi.four v hv

theorem nodup_rotation {v : ℕ} (hv : v < i.1.1) : (i.rotation v).Nodup :=
  (hi.rotSys v hv).1

theorem mem_rotation {v k : ℕ} (hv : v < i.1.1) (hk : k ∈ i.rotation v) :
    k < i.1.2.1.length ∧ ((i.edge k).1 = v ∨ (i.edge k).2 = v) :=
  (hi.rotSys v hv).2.1 k hk

theorem mem_rotation_of {v k : ℕ} (hv : v < i.1.1) (hk : k < i.1.2.1.length)
    (h : (i.edge k).1 = v ∨ (i.edge k).2 = v) : k ∈ i.rotation v :=
  (hi.rotSys v hv).2.2 k hk h

theorem edge_lt {k : ℕ} (hk : k < i.1.2.1.length) :
    (i.edge k).1 < i.1.1 ∧ (i.edge k).2 < i.1.1 ∧ (i.edge k).1 ≠ (i.edge k).2 := by
  have : i.edge k = i.1.2.1[k] := List.getD_eq_getElem _ _ hk
  rw [this]
  exact hi.edgesValid _ (List.getElem_mem hk)

theorem dartEdge_eq {v : ℕ} (hv : v < i.1.1) (j : ZMod 4) :
    i.dartEdge v j = (i.rotation v)[j.val]'(by rw [hi.length_rotation hv]; exact j.val_lt) :=
  List.getD_eq_getElem _ _ _

theorem dartEdge_mem {v : ℕ} (hv : v < i.1.1) (j : ZMod 4) :
    i.dartEdge v j ∈ i.rotation v := by
  rw [hi.dartEdge_eq hv]
  exact List.getElem_mem _

theorem dartEdge_lt {v : ℕ} (hv : v < i.1.1) (j : ZMod 4) :
    i.dartEdge v j < i.1.2.1.length :=
  (hi.mem_rotation hv (hi.dartEdge_mem hv j)).1

theorem other_lt {v k : ℕ} (hk : k < i.1.2.1.length) : i.other v k < i.1.1 := by
  unfold other
  split_ifs
  · exact (hi.edge_lt hk).2.1
  · exact (hi.edge_lt hk).1

theorem other_ne {v k : ℕ} (hk : k < i.1.2.1.length)
    (hv : (i.edge k).1 = v ∨ (i.edge k).2 = v) : i.other v k ≠ v := by
  unfold other
  have hne := (hi.edge_lt hk).2.2
  split_ifs with h
  · intro h'; exact hne (h.trans h'.symm)
  · rcases hv with hv | hv
    · exact absurd hv h
    · intro h'; exact hne (h'.trans hv.symm)

theorem other_other {v k : ℕ} (hk : k < i.1.2.1.length)
    (hv : (i.edge k).1 = v ∨ (i.edge k).2 = v) : i.other (i.other v k) k = v := by
  have hne := (hi.edge_lt hk).2.2
  unfold other
  by_cases h : (i.edge k).1 = v
  · rw [ite_eq_left h, ite_eq_right hne]; exact h
  · rw [ite_eq_right h, ite_eq_left rfl]; exact hv.resolve_left h

omit hi in
theorem other_endpoint (v k : ℕ) :
    (i.edge k).1 = i.other v k ∨ (i.edge k).2 = i.other v k := by
  unfold other
  split_ifs <;> simp

theorem idxOf_dartEdge {v : ℕ} (hv : v < i.1.1) (j : ZMod 4) :
    (i.rotation v).idxOf (i.dartEdge v j) = j.val := by
  rw [hi.dartEdge_eq hv, (hi.nodup_rotation hv).idxOf_getElem]

theorem dartEdge_idxOf {v k : ℕ} (hv : v < i.1.1) (hk : k ∈ i.rotation v) :
    i.dartEdge v ((i.rotation v).idxOf k : ZMod 4) = k := by
  have hlt : (i.rotation v).idxOf k < 4 := by
    rw [← hi.length_rotation hv]; exact List.idxOf_lt_length_of_mem hk
  have : ((((i.rotation v).idxOf k : ℕ) : ZMod 4)).val = (i.rotation v).idxOf k :=
    ZMod.val_cast_of_lt hlt
  rw [hi.dartEdge_eq hv]
  have key : ∀ (t : ℕ) (ht : t < (i.rotation v).length), t = (i.rotation v).idxOf k →
      (i.rotation v)[t]'ht = k := by
    intro t ht h
    subst h
    exact List.getElem_idxOf _
  exact key _ _ this

/-! ### The map -/

theorem dartEdge_endpoint {v : ℕ} (hv : v < i.1.1) (j : ZMod 4) :
    (i.edge (i.dartEdge v j)).1 = v ∨ (i.edge (i.dartEdge v j)).2 = v :=
  (hi.mem_rotation hv (hi.dartEdge_mem hv j)).2

/- The edge involution on the darts of a valid plane instance. -/
def alphaFun (d : Fin i.1.1 × ZMod 4) : Fin i.1.1 × ZMod 4 :=
  (⟨i.other d.1 (i.dartEdge d.1 d.2), hi.other_lt (hi.dartEdge_lt d.1.2 d.2)⟩,
    ((i.rotation (i.other d.1 (i.dartEdge d.1 d.2))).idxOf (i.dartEdge d.1 d.2) : ZMod 4))

theorem mem_rotation_other {v : ℕ} (hv : v < i.1.1) (j : ZMod 4) :
    i.dartEdge v j ∈ i.rotation (i.other v (i.dartEdge v j)) :=
  hi.mem_rotation_of (hi.other_lt (hi.dartEdge_lt hv j)) (hi.dartEdge_lt hv j)
    (other_endpoint _ _)

theorem dartEdge_alphaFun (d : Fin i.1.1 × ZMod 4) :
    i.dartEdge (hi.alphaFun d).1 (hi.alphaFun d).2 = i.dartEdge d.1 d.2 :=
  hi.dartEdge_idxOf (hi.other_lt (hi.dartEdge_lt d.1.2 d.2)) (hi.mem_rotation_other d.1.2 d.2)

theorem alphaFun_alphaFun (d : Fin i.1.1 × ZMod 4) : hi.alphaFun (hi.alphaFun d) = d := by
  have he := hi.dartEdge_alphaFun d
  have hv : i.other (hi.alphaFun d).1 (i.dartEdge d.1 d.2) = d.1 :=
    hi.other_other (hi.dartEdge_lt d.1.2 d.2) (hi.dartEdge_endpoint d.1.2 d.2)
  refine Prod.ext (Fin.ext ?_) ?_
  · change i.other (hi.alphaFun d).1 (i.dartEdge (hi.alphaFun d).1 (hi.alphaFun d).2) = d.1
    rw [he, hv]
  · change (((i.rotation (i.other (hi.alphaFun d).1
        (i.dartEdge (hi.alphaFun d).1 (hi.alphaFun d).2))).idxOf
        (i.dartEdge (hi.alphaFun d).1 (hi.alphaFun d).2) : ℕ) : ZMod 4) = d.2
    rw [he, hv, hi.idxOf_dartEdge d.1.2]
    exact ZMod.natCast_zmod_val d.2

theorem alphaFun_ne (d : Fin i.1.1 × ZMod 4) : hi.alphaFun d ≠ d := by
  intro h
  have := congrArg (fun x => x.1.val) h
  exact hi.other_ne (hi.dartEdge_lt d.1.2 d.2) (hi.dartEdge_endpoint d.1.2 d.2) this

/-- **The four-regular map of a valid plane instance.** The dart $(v, i)$ is the $i$-th entry of the
cyclic order at $v$, and the edge involution sends it to the dart of the same edge at its other
end.

Source: introduced here. -/
def toMap : Map (Fin i.1.1) where
  α := Function.Involutive.toPerm hi.alphaFun hi.alphaFun_alphaFun
  α_α := hi.alphaFun_alphaFun
  α_ne := hi.alphaFun_ne

theorem toMap_α_apply (d : Fin i.1.1 × ZMod 4) : hi.toMap.α d = hi.alphaFun d := rfl

/-! ### Darts as natural numbers -/

omit hi in
theorem dartNat_div_two (d : Fin i.1.1 × ZMod 4) : i.dartNat d / 2 = i.dartEdge d.1 d.2 := by
  unfold dartNat; split_ifs <;> omega

omit hi in
theorem dartNat_mod_two (d : Fin i.1.1 × ZMod 4) :
    i.dartNat d % 2 = if (i.edge (i.dartEdge d.1 d.2)).1 = d.1 then 0 else 1 := by
  unfold dartNat; split_ifs <;> omega

theorem dartNat_lt (d : Fin i.1.1 × ZMod 4) : i.dartNat d < 2 * i.1.2.1.length := by
  have := hi.dartEdge_lt d.1.2 d.2
  unfold dartNat; split_ifs <;> omega

theorem tail_dartNat (d : Fin i.1.1 × ZMod 4) : i.tail (i.dartNat d) = d.1 := by
  unfold tail
  rw [dartNat_div_two, dartNat_mod_two]
  split_ifs with h1 h2 h2
  · exact h1
  · simp at h2
  · simp at h2
  · exact (hi.dartEdge_endpoint d.1.2 d.2).resolve_left h1

theorem dartNat_injective : Function.Injective i.dartNat := by
  intro d e h
  have ht : d.1 = e.1 := Fin.ext (by rw [← hi.tail_dartNat d, ← hi.tail_dartNat e, h])
  have hk : i.dartEdge d.1 d.2 = i.dartEdge e.1 e.2 := by
    rw [← dartNat_div_two d, ← dartNat_div_two e, h]
  refine Prod.ext ht ?_
  have := congrArg (fun k => (i.rotation d.1).idxOf k) hk
  rw [hi.idxOf_dartEdge d.1.2, show (d.1 : ℕ) = e.1 from congrArg Fin.val ht,
    hi.idxOf_dartEdge e.1.2] at this
  exact ZMod.val_injective _ this

theorem tail_lt {x : ℕ} (hx : x < 2 * i.1.2.1.length) : i.tail x < i.1.1 := by
  have hk : x / 2 < i.1.2.1.length := by omega
  unfold tail
  split_ifs
  · exact (hi.edge_lt hk).1
  · exact (hi.edge_lt hk).2.1

/- Every instance dart below `2m` is the encoding of a dart of the map. -/
theorem exists_dartNat {x : ℕ} (hx : x < 2 * i.1.2.1.length) :
    ∃ d, i.dartNat d = x := by
  have hk : x / 2 < i.1.2.1.length := by omega
  have hv := hi.tail_lt hx
  have hmem : x / 2 ∈ i.rotation (i.tail x) := hi.mem_rotation_of hv hk (i.tail_endpoint x)
  refine ⟨(⟨i.tail x, hv⟩, ((i.rotation (i.tail x)).idxOf (x / 2) : ZMod 4)), ?_⟩
  unfold dartNat
  simp only
  rw [hi.dartEdge_idxOf hv hmem]
  unfold tail
  have hne := (hi.edge_lt hk).2.2
  split_ifs <;> omega

theorem next_eq {w k : ℕ} (hw : w < i.1.1) (hk : k ∈ i.rotation w) :
    i.next w k = i.dartEdge w (((i.rotation w).idxOf k : ℕ) + 1 : ZMod 4) := by
  unfold next dartEdge
  rw [hi.length_rotation hw]
  congr 1
  have hlt : (i.rotation w).idxOf k < 4 := by
    rw [← hi.length_rotation hw]; exact List.idxOf_lt_length_of_mem hk
  generalize (i.rotation w).idxOf k = t at hlt ⊢
  interval_cases t <;> rfl

/- **The instance's face successor is the face permutation of the map.** -/
theorem faceStep_dartNat (d : Fin i.1.1 × ZMod 4) :
    i.faceStep (i.dartNat d) = i.dartNat (hi.toMap.φ d) := by
  set k := i.dartEdge d.1 d.2 with hk
  have hkm : k < i.1.2.1.length := hi.dartEdge_lt d.1.2 d.2
  have hne := (hi.edge_lt hkm).2.2
  have hx2 : i.dartNat d / 2 = k := dartNat_div_two d
  have hxm : i.dartNat d % 2 = if (i.edge k).1 = d.1 then 0 else 1 := dartNat_mod_two d
  have hφ : hi.toMap.φ d = rot (hi.alphaFun d) := rfl
  rw [hφ]
  unfold faceStep
  simp only
  generalize hx : i.dartNat d = x at hx2 hxm ⊢
  have hx'2 : (if x % 2 = 0 then x + 1 else x - 1) / 2 = k := by split_ifs <;> omega
  have hx'm : (if x % 2 = 0 then x + 1 else x - 1) % 2 =
      if (i.edge k).1 = d.1 then 1 else 0 := by
    split_ifs at hxm ⊢ <;> omega
  have htail : i.tail (if x % 2 = 0 then x + 1 else x - 1) = i.other d.1 k := by
    unfold tail other
    rw [hx'2, hx'm]
    by_cases h : (i.edge k).1 = d.1 <;> simp [h]
  rw [hx'2, htail]
  have hw := hi.other_lt (v := d.1) hkm
  rw [hi.next_eq hw (hi.mem_rotation_other d.1.2 d.2)]
  rfl

/-! ### Faces, size and connectivity -/

theorem exists_dartNat_iff (x : ℕ) : x < 2 * i.1.2.1.length ↔ ∃ d, i.dartNat d = x :=
  ⟨hi.exists_dartNat, fun ⟨d, hd⟩ => hd ▸ hi.dartNat_lt d⟩

/- **The instance's face count is the number of faces of the map.** -/
theorem numFaces_eq : i.numFaces = hi.toMap.numFaces := by
  unfold PlaneTurningCostInstance.numFaces Map.numFaces
  exact Equiv.Perm.length_filter_orbitMin hi.toMap.φ i.dartNat hi.dartNat_injective _
      hi.exists_dartNat_iff
    i.faceStep hi.faceStep_dartNat

/- Every vertex has four darts and every edge two, so `m = 2n`. -/
theorem two_mul_length : 2 * i.1.2.1.length = 4 * i.1.1 := by
  classical
  have h1 : (Finset.univ.image i.dartNat).card = Fintype.card (Fin i.1.1 × ZMod 4) :=
    Finset.card_image_of_injective _ hi.dartNat_injective
  have h2 : Finset.univ.image i.dartNat = Finset.range (2 * i.1.2.1.length) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact (hi.exists_dartNat_iff x).symm
  rw [h2, Finset.card_range, Fintype.card_prod, Fintype.card_fin, ZMod.card] at h1
  rw [h1]; ring

theorem isPlane (heuler : i.1.1 + i.numFaces = i.1.2.1.length + 2) : hi.toMap.IsPlane := by
  unfold Map.IsPlane
  rw [← hi.numFaces_eq, Fintype.card_fin]
  have := hi.two_mul_length
  omega

theorem multigraph_ends (k : Fin i.1.2.1.length) :
    (i.1.multigraph hi.edgesValid).ends k =
      s(⟨(i.edge k).1, (hi.edge_lt k.2).1⟩, ⟨(i.edge k).2, (hi.edge_lt k.2).2.1⟩) := by
  have h : i.edge k = i.1.2.1.get k := List.getD_eq_getElem _ _ k.2
  simp only [TurningCostInstance.multigraph]
  congr 1 <;> ext <;> simp [h]

theorem reach_rot (d : Fin i.1.1 × ZMod 4) (j : ZMod 4) :
    Relation.ReflTransGen (fun a b => b = hi.toMap.α a ∨ b = rot a) d (d.1, j) := by
  have key : ∀ t : ℕ, Relation.ReflTransGen (fun a b => b = hi.toMap.α a ∨ b = rot a) d
      (d.1, d.2 + t) := by
    intro t
    induction t with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ t ih =>
      refine ih.tail (Or.inr ?_)
      rw [rot_apply]
      push_cast
      ring_nf
  have := key (j - d.2).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/- **The map of a connected instance is connected.** -/
theorem connected (hconn : (i.1.multigraph hi.edgesValid).underlying.Connected) :
    hi.toMap.Connected := by
  set R := Relation.ReflTransGen (fun a b : Fin i.1.1 × ZMod 4 => b = hi.toMap.α a ∨ b = rot a)
  -- crossing an edge of the underlying graph
  have hadj : ∀ u w : Fin i.1.1, (i.1.multigraph hi.edgesValid).underlying.Adj u w →
      R (u, 0) (w, 0) := by
    intro u w huw
    have hne' : u ≠ w := huw.ne
    rw [SimpleGraph.EdgeIndexedMultigraph.underlying_adj] at huw
    obtain ⟨e, he⟩ := huw
    rw [hi.multigraph_ends] at he
    have hends : ((i.edge e).1 = u ∧ (i.edge e).2 = w) ∨ ((i.edge e).1 = w ∧ (i.edge e).2 = u) := by
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    have hu : (i.edge e).1 = u ∨ (i.edge e).2 = u := by
      rcases hends with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hmem := hi.mem_rotation_of u.2 e.2 hu
    have hdj : i.dartEdge u ((i.rotation u).idxOf (e : ℕ) : ZMod 4) = e :=
        hi.dartEdge_idxOf u.2 hmem
    have hother : i.other u (e : ℕ) = w := by
      unfold other
      have hne : (u : ℕ) ≠ w := fun h => hne' (Fin.ext h)
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, h2]
      · rw [ite_eq_right (by rw [h1]; exact Ne.symm hne), h1]
    have hα1 : (hi.toMap.α (u, ((i.rotation u).idxOf (e : ℕ) : ZMod 4))).1 = w :=
      Fin.ext (by
        change i.other u (i.dartEdge u ((i.rotation u).idxOf (e : ℕ) : ZMod 4)) = w
        rw [hdj, hother])
    have h3 := hi.reach_rot (hi.toMap.α (u, ((i.rotation u).idxOf (e : ℕ) : ZMod 4))) 0
    rw [hα1] at h3
    exact ((hi.reach_rot (u, 0) _).tail (Or.inl rfl)).trans h3
  have hwalk : ∀ (u w : Fin i.1.1) (p : (i.1.multigraph hi.edgesValid).underlying.Walk u w),
      R (u, 0) (w, 0) := by
    intro u w p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  intro d d'
  obtain ⟨p⟩ := hconn.preconnected d.1 d'.1
  exact ((hi.reach_rot d 0).trans (hwalk _ _ p)).trans (hi.reach_rot (d'.1, 0) d'.2)

end Valid

end PlaneTurningCostInstance

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
