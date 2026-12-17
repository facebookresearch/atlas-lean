/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Embed
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Blowup

/-!
# The edge list of a tree, by addresses

The weighted edges of the graph of a tree are, in order, the edges named by its edge addresses:
each joins the vertex at the parent address to the vertex at the address and has the length of
the address.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {n : ℕ}

/- The graph vertex at an address: the leaf label at a leaf, the address otherwise. -/
def vert (T : UTree (Fin n)) (a : List Bool) : BVert n :=
  match usub T a with
  | some (.leaf i) => .inl i
  | _ => .inr a

/- The weighted edge named by an address. -/
noncomputable def ent (T : UTree (Fin n)) (v : List Bool) : BVert n × BVert n × ℝ :=
  (vert T (par v), vert T v, uw T v)

theorem vert_of_usub {T : UTree (Fin n)} {a : List Bool} {t : RTree (Fin n)}
    (h : usub T a = some t) : vert T a = rootVert a t := by
  unfold vert; rw [h]; cases t <;> rfl

theorem par_append {pre : List Bool} (hp : pre ≠ []) (c : Bool) : par (pre ++ [c]) = pre := by
  have : pre ++ [c] ≠ [true] := by
    intro h; have := congrArg List.length h; simp only [List.length_append, List.length_cons,
        List.length_nil, zero_add, Nat.add_eq_right, List.length_eq_zero_iff] at this; exact hp this
  simp [par, this]

theorem rEdgesAt_eq_map {T : UTree (Fin n)} :
    ∀ (t : RTree (Fin n)) (pre : List Bool), pre ≠ [] → usub T pre = some t →
      rEdgesAt pre t = (raddrs t).map fun q => ent T (pre ++ q) := by
  intro t
  induction t with
  | leaf i => intro pre _ _; simp [rEdgesAt, raddrs]
  | node a l b r ihl ihr =>
    intro pre hp ht
    obtain ⟨hl, hr⟩ := usub_append_node ht
    have hl0 : pre ++ [false] ≠ [] := by simp
    have hr0 : pre ++ [true] ≠ [] := by simp
    simp only [rEdgesAt, raddrs, List.map_cons, List.map_append, List.map_map]
    rw [ihl _ hl0 hl, ihr _ hr0 hr]
    congr 1
    · simp only [ent, par_append hp, vert_of_usub ht, vert_of_usub hl, uw_append ht
        (by simp : [false] ≠ [])]
      rfl
    · congr 1
      · simp only [ent, par_append hp, vert_of_usub ht, vert_of_usub hr, uw_append ht
          (by simp : [true] ≠ [])]
        rfl
      · congr 1
        · refine List.map_congr_left fun q _ => ?_
          simp
        · refine List.map_congr_left fun q _ => ?_
          simp

/- **The edge list of a tree is the list of edges named by its addresses.** -/
theorem uEdgesG_eq_map (T : UTree (Fin n)) : uEdgesG T = (uaddrs T).map (ent T) := by
  simp only [uEdgesG, uaddrs, List.map_cons, List.map_append, List.map_map]
  have hl : usub T [false] = some T.left := by simp [usub, rsub]
  have hr : usub T [true] = some T.right := by simp [usub, rsub]
  rw [rEdgesAt_eq_map _ [false] (by simp) hl, rEdgesAt_eq_map _ [true] (by simp) hr]
  congr 1
  · simp only [ent, show par [true] = [false] by simp [par], vert_of_usub hl, vert_of_usub hr]
    rfl

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
