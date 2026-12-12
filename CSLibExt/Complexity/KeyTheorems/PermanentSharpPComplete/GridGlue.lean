/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.GridStages

/-!
# The stages of the grid-matrix emitter compute the query

`pairStage_items`: the pair stage applied to the items of a grid matrix gives the dimension in
unary followed by the entries in row-major order. The descriptor codes of the items are bounded
by `descBound` (`items_desc_le`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

open Cslib.Complexity.DenseSAT

theorem flatMap_range_map (N : ℕ) (h : ℕ → ℕ → Bool) :
    (List.range N).flatMap (fun i => (List.range N).map (h i)) =
      (List.range (N * N)).map (fun t => h (t / N) (t % N)) := by
  suffices H : ∀ n, (List.range n).flatMap (fun i => (List.range N).map (h i)) =
      (List.range (n * N)).map (fun t => h (t / N) (t % N)) from H N
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' : j < N := List.mem_range.1 hj
    simp only [Function.comp_apply]
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj']; simp
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']

theorem cmpCoord_lt (a b : ℕ) : (cmpCoord a b = .lt) = decide (b < a) := by
  unfold cmpCoord; split_ifs <;> simp_all
theorem cmpCoord_eq (a b : ℕ) : (cmpCoord a b = .eq) = decide (b = a) := by
  unfold cmpCoord; split_ifs <;> simp_all; omega
theorem cmpCoord_succ (a b : ℕ) : (cmpCoord a b = .succ) = decide (b = a + 1) := by
  unfold cmpCoord; split_ifs <;> simp_all; omega

theorem bflags_lt (n a : ℕ) : bflags n a < 4 := by
  unfold bflags; split_ifs <;> omega

theorem featOf_bflags (n a b : ℕ) :
    GridRule.featOf (cmpCoord a b) (bflags n a) (bflags n b) = feat n a b := by
  simp only [GridRule.featOf, feat, bflags, cmpCoord_lt, cmpCoord_eq, cmpCoord_succ]
  congr 1 <;> split_ifs <;> simp_all <;> omega

theorem slotCode_lt (o : Option Bool) : slotCode o < 3 := by
  rcases o with _ | _ | _ <;> simp [slotCode]

theorem slotOfCode_slotCode (o : Option Bool) : slotOfCode (slotCode o) = o := by
  rcases o with _ | _ | _ <;> simp [slotCode, slotOfCode]

namespace GridRule

variable (g : GridRule)

/-- **Bound on descriptor codes.** For a grid rule with $K$ offset kinds, the number
$3 \cdot 4 \cdot 4 \cdot K \cdot 4$. -/
def descBound : ℕ := 3 * 4 * 4 * g.nKinds * 4

theorem descCode_lt {p fr fs κ fj : ℕ} (hp : p < 3) (hr : fr < 4) (hs : fs < 4)
    (hκ : κ < g.nKinds) (hj : fj < 4) : g.descCode p fr fs κ fj < g.descBound := by
  unfold descCode descBound
  have hm : g.nKinds * fj ≤ g.nKinds * 3 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem descCode_mod3 {p fr fs κ fj : ℕ} (hp : p < 3) :
    g.descCode p fr fs κ fj % 3 = p := by
  unfold descCode; omega

theorem descCode_fr {p fr fs κ fj : ℕ} (hp : p < 3) (hr : fr < 4) :
    g.descCode p fr fs κ fj / 3 % 4 = fr := by
  unfold descCode; omega

theorem descCode_fs {p fr fs κ fj : ℕ} (hp : p < 3) (hr : fr < 4) (hs : fs < 4) :
    g.descCode p fr fs κ fj / 3 / 4 % 4 = fs := by
  unfold descCode; omega

theorem descCode_rest {p fr fs κ fj : ℕ} (hp : p < 3) (hr : fr < 4) (hs : fs < 4) :
    g.descCode p fr fs κ fj / 3 / 4 / 4 = κ + g.nKinds * fj := by
  unfold descCode; omega

theorem kindOf_descCode {p fr fs κ fj : ℕ} (hp : p < 3) (hr : fr < 4) (hs : fs < 4)
    (hκ : κ < g.nKinds) : (g.kindOf (g.descCode p fr fs κ fj)).val = κ := by
  simp only [kindOf, descCode_rest g hp hr hs]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hκ]

theorem descCode_fj {p fr fs κ fj : ℕ} (hp : p < 3) (hr : fr < 4) (hs : fs < 4)
    (hκ : κ < g.nKinds) : g.descCode p fr fs κ fj / 3 / 4 / 4 / g.nKinds = fj := by
  rw [descCode_rest g hp hr hs]
  have hK : 0 < g.nKinds := by simp [nKinds]
  rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hκ, Nat.zero_add]

theorem pairRule_item (φ : CNF) (m V k i i' : ℕ) :
    g.pairRule (g.item φ m V k i).1 (g.item φ m V k i').1
      (cmpCoord (g.item φ m V k i).2.1 (g.item φ m V k i').2.1)
      (cmpCoord (g.item φ m V k i).2.2.1 (g.item φ m V k i').2.2.1)
      (cmpCoord (g.item φ m V k i).2.2.2 (g.item φ m V k i').2.2.2) = g.entry φ m V k i i' := by
  simp only [item, pairRule, entry]
  have hκ : ∀ α, (g.kind k α).val < g.nKinds := fun α => (g.kind k α).isLt
  rw [descCode_mod3 g (slotCode_lt _), descCode_mod3 g (slotCode_lt _),
    slotOfCode_slotCode, slotOfCode_slotCode,
    descCode_fr g (slotCode_lt _) (bflags_lt _ _), descCode_fr g (slotCode_lt _) (bflags_lt _ _),
    descCode_fs g (slotCode_lt _) (bflags_lt _ _) (bflags_lt _ _),
    descCode_fs g (slotCode_lt _) (bflags_lt _ _) (bflags_lt _ _),
    descCode_fj g (slotCode_lt _) (bflags_lt _ _) (bflags_lt _ _) (hκ _),
    descCode_fj g (slotCode_lt _) (bflags_lt _ _) (bflags_lt _ _) (hκ _),
    featOf_bflags, featOf_bflags, featOf_bflags]
  congr 1 <;> apply Fin.ext <;> exact kindOf_descCode g (slotCode_lt _) (bflags_lt _ _)
    (bflags_lt _ _) (hκ _)

theorem items_desc_le (φ : CNF) (m V k : ℕ) :
    ∀ x ∈ g.items φ m V k, x.1 ≤ g.descBound := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact (g.descCode_lt (slotCode_lt _) (bflags_lt _ _) (bflags_lt _ _) (g.kind k _).isLt
    (bflags_lt _ _)).le

theorem pairStage_items (φ : CNF) (m V k : ℕ) :
    pairStage g.pairRule (g.items φ m V k) =
      unary (g.size m V k) ++ (List.range (g.size m V k * g.size m V k)).map
        (fun t => g.entry φ m V k (t / g.size m V k) (t % g.size m V k)) := by
  simp only [pairStage, items, List.length_map, List.length_range, pairBits, List.flatMap_map,
    List.map_map]
  congr 1
  rw [← flatMap_range_map]
  congr 1
  funext i
  apply List.map_congr_left
  intro j _
  exact g.pairRule_item φ m V k i j

theorem frame_pairStage_items (φ : CNF) (m V k : ℕ) :
    frameEntries (g.size m V k)
      ((List.range (g.size m V k * g.size m V k)).map
        (fun t => g.entry φ m V k (t / g.size m V k) (t % g.size m V k))) = g.query φ m V k := by
  simp only [frameEntries, query, entries, List.map_map]
  rfl

end GridRule

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
