/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlaneATrail.Decider
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# Correctness of the explicit decider

`decider_eq` : the explicit decider computes `decide i.IsYes`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace PlaneTurningCostInstance

open MetaMathlibExt.ReachClosure MetaMathlibExt.FourRegularMap Equiv Equiv.Perm SimpleGraph
  SimpleGraph.EdgeIndexedMultigraph

variable (i : PlaneTurningCostInstance)

/-! ### Well-formedness and four-regularity -/

theorem wfCheck_iff : i.wfCheck = true ↔ i.1.WellFormed := by
  unfold wfCheck TurningCostInstance.WellFormed TurningCostInstance.EdgesValid
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  tauto

theorem le_length_of_fourRegular (h : i.IsFourRegular) : i.1.1 ≤ i.2.length := by
  by_contra hlt
  push Not at hlt
  have := h i.2.length hlt
  unfold rotation at this
  rw [List.getD_eq_default _ _ le_rfl] at this
  simp at this

theorem verts_eq (h : i.1.1 ≤ i.2.length) : i.verts = List.range i.1.1 := by
  unfold verts; rw [min_eq_left h]

theorem mem_verts {v : ℕ} (h : i.1.1 ≤ i.2.length) : v ∈ i.verts ↔ v < i.1.1 := by
  rw [i.verts_eq h, List.mem_range]

theorem rotCheckAt_iff (v : ℕ) : i.rotCheckAt v = true ↔ (i.rotation v).Nodup ∧
    (∀ k ∈ i.rotation v, k < i.1.2.1.length ∧ ((i.edge k).1 = v ∨ (i.edge k).2 = v)) ∧
    ∀ k < i.1.2.1.length, ((i.edge k).1 = v ∨ (i.edge k).2 = v) → k ∈ i.rotation v := by
  unfold rotCheckAt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun k hk he => (h3 k hk).resolve_left (not_not.2 he)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun k hk => ?_⟩
    by_cases he : (i.edge k).1 = v ∨ (i.edge k).2 = v
    · exact Or.inr (h3 k hk he)
    · exact Or.inl he

/-! ### Connectivity -/

theorem mem_predsV (u w : ℕ) : u ∈ i.predsV w ↔
    ∃ p ∈ i.1.2.1, (p.1 = w ∧ u = p.2) ∨ (p.1 ≠ w ∧ p.2 = w ∧ u = p.1) := by
  unfold predsV
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l, ⟨p, hp, rfl⟩, hu⟩
    refine ⟨p, hp, ?_⟩
    split_ifs at hu with h1 h2
    · exact Or.inl ⟨h1, by simpa using hu⟩
    · exact Or.inr ⟨h1, h2, by simpa using hu⟩
    · simp at hu
  · rintro ⟨p, hp, h⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
    · simp [h1]
    · simp [h1, h2]

theorem adj_iff (hev : i.1.EdgesValid) (u w : Fin i.1.1) :
    (i.1.multigraph hev).underlying.Adj u w ↔ (u : ℕ) ∈ i.predsV w := by
  rw [EdgeIndexedMultigraph.underlying_adj, mem_predsV]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : i.1.2.1.get k ∈ i.1.2.1 := List.get_mem _ _
    refine ⟨i.1.2.1.get k, hmem, ?_⟩
    have hne := (hev _ hmem).2.2
    simp only [TurningCostInstance.multigraph] at hk
    rcases Sym2.eq_iff.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      simp only at h1' h2'
      right
      exact ⟨fun h => hne (h.trans h2'.symm), h2', h1'.symm⟩
    · have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      simp only at h1' h2'
      exact Or.inl ⟨h1', h2'.symm⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨k, rfl⟩ := List.get_of_mem hp
    refine ⟨k, ?_⟩
    simp only [TurningCostInstance.multigraph]
    rcases h with ⟨h1, h2⟩ | ⟨-, h2, h3⟩
    · rw [Sym2.eq_swap]
      congr 1
      · exact Fin.ext h2.symm
      · exact Fin.ext h1
    · congr 1
      · exact Fin.ext h3.symm
      · exact Fin.ext h2

theorem lt_of_mem_predsV (hev : i.1.EdgesValid) {u w : ℕ} (h : u ∈ i.predsV w) : u < i.1.1 := by
  obtain ⟨p, hp, h⟩ := (i.mem_predsV u w).1 h
  have := hev p hp
  rcases h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
  · exact this.2.1
  · exact this.1

theorem length_closure (N : ℕ) (preds : ℕ → List ℕ) (s : ℕ) : (closure N preds s).length = N := by
  unfold closure
  rw [foldl_round, length_init]
  have : ∀ j, ((round preds)^[j] (init N s)).length = N := by
    intro j
    induction j with
    | zero => exact length_init s
    | succ j ih => rw [Function.iterate_succ_apply', length_round, ih]
  exact this N

theorem connCheck_iff (hev : i.1.EdgesValid) :
    i.connCheck = true ↔ (i.1.multigraph hev).underlying.Connected := by
  set G := (i.1.multigraph hev).underlying
  have hR : ∀ u w : Fin i.1.1, G.Adj u w ↔ ((u : ℕ) < i.1.1 ∧ (u : ℕ) ∈ i.predsV w) := by
    intro u w
    rw [i.adj_iff hev]
    exact ⟨fun h => ⟨u.2, h⟩, fun h => h.2⟩
  have hreach : ∀ (hn : 0 < i.1.1) (w : Fin i.1.1), G.Reachable ⟨0, hn⟩ w ↔
      Relation.ReflTransGen (fun d e => d < i.1.1 ∧ d ∈ i.predsV e) 0 w := by
    intro hn w
    rw [SimpleGraph.reachable_iff_reflTransGen]
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact ih.tail ((hR _ _).1 hab)
    · intro h
      have key : ∀ w' : ℕ, Relation.ReflTransGen (fun d e => d < i.1.1 ∧ d ∈ i.predsV e) 0 w' →
          ∀ hw : w' < i.1.1, Relation.ReflTransGen G.Adj ⟨0, hn⟩ ⟨w', hw⟩ := by
        intro w' h
        induction h with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | tail _ hxy ih =>
          intro hw
          exact (ih hxy.1).tail ((hR ⟨_, hxy.1⟩ ⟨_, hw⟩).2 hxy)
      exact key w h w.2
  unfold connCheck
  simp only [Bool.and_eq_true, List.all_eq_true, id_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hall, hn⟩
    have h0 : ∀ w : Fin i.1.1, G.Reachable ⟨0, hn⟩ w := by
      intro w
      rw [hreach hn w, ← closure_iff hn w.2]
      have hl := length_closure i.1.1 i.predsV 0
      have := hall ((closure i.1.1 i.predsV 0)[(w : ℕ)]'(by rw [hl]; exact w.2))
        (List.getElem_mem _)
      rwa [List.getD_eq_getElem _ _ (by rw [hl]; exact w.2)]
    have : Nonempty (Fin i.1.1) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  · intro hc
    have hn : 0 < i.1.1 := by
      obtain ⟨v⟩ := hc.nonempty
      exact lt_of_le_of_lt (Nat.zero_le _) v.2
    refine ⟨fun b hb => ?_, hn⟩
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hb
    have hl := length_closure i.1.1 i.predsV 0
    rw [hl] at hw
    rw [← List.getD_eq_getElem _ false, closure_iff hn hw, ← hreach hn ⟨w, hw⟩]
    exact hc.preconnected _ _

/-! ### The structural checks -/

theorem facesCount_eq : i.facesCount = i.numFaces := rfl

theorem structCheck_iff : i.structCheck = true ↔
    i.1.WellFormed ∧ i.IsConnectedPlane ∧ i.IsFourRegular := by
  unfold structCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, wfCheck_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hw, hle⟩, hv⟩, hm⟩, hc⟩, he⟩
    have h4 : i.IsFourRegular := fun v hv' => (hv v ((i.mem_verts hle).2 hv')).1
    have hrot : i.IsRotationSystem := fun v hv' =>
      (i.rotCheckAt_iff v).1 (hv v ((i.mem_verts hle).2 hv')).2
    exact ⟨hw, ⟨hrot, hm, ⟨hw.1, (i.connCheck_iff hw.1).1 hc⟩, by rw [← facesCount_eq]; exact he⟩,
      h4⟩
  · rintro ⟨hw, ⟨hrot, hm, ⟨hev, hc⟩, he⟩, h4⟩
    have hle := i.le_length_of_fourRegular h4
    refine ⟨⟨⟨⟨⟨hw, hle⟩, fun v hv' => ?_⟩, hm⟩, (i.connCheck_iff hw.1).2 hc⟩, by
      rw [facesCount_eq]; exact he⟩
    have hv'' := (i.mem_verts hle).1 hv'
    exact ⟨h4 v hv'', (i.rotCheckAt_iff v).2 (hrot v hv'')⟩

/-! ### Darts as numbers -/

/- The number `4 v + j` of the dart `(v, j)`. -/
def toN {n : ℕ} (d : Fin n × ZMod 4) : ℕ := 4 * (d.1 : ℕ) + d.2.val

theorem val_lt_four (j : ZMod 4) : j.val < 4 := ZMod.val_lt j

theorem toN_mk {n : ℕ} (v : Fin n) (j : ZMod 4) : toN (v, j) = 4 * (v : ℕ) + j.val := rfl

theorem toN_div {n : ℕ} (d : Fin n × ZMod 4) : toN d / 4 = d.1 := by
  have : d.2.val < 4 := val_lt_four d.2
  change (4 * (d.1 : ℕ) + d.2.val) / 4 = d.1
  omega

theorem toN_mod {n : ℕ} (d : Fin n × ZMod 4) : toN d % 4 = d.2.val := by
  have : d.2.val < 4 := val_lt_four d.2
  change (4 * (d.1 : ℕ) + d.2.val) % 4 = d.2.val
  omega

theorem toN_lt {n : ℕ} (d : Fin n × ZMod 4) : toN d < 4 * n := by
  have : d.2.val < 4 := val_lt_four d.2
  have := d.1.2
  change 4 * (d.1 : ℕ) + d.2.val < 4 * n
  omega

theorem toN_injective {n : ℕ} : Function.Injective (toN (n := n)) := by
  intro d e h
  have h1 := toN_div d
  have h2 := toN_mod d
  rw [h] at h1 h2
  rw [toN_div] at h1
  rw [toN_mod] at h2
  exact Prod.ext (Fin.ext h1.symm) (ZMod.val_injective _ h2.symm)

/- The dart numbered `e`, for `e < 4 n`. -/
def ofN {n : ℕ} (e : ℕ) (he : e < 4 * n) : Fin n × ZMod 4 :=
    (⟨e / 4, by omega⟩, ((e % 4 : ℕ) : ZMod 4))

theorem toN_ofN {n : ℕ} (e : ℕ) (he : e < 4 * n) : toN (ofN e he) = e := by
  change 4 * (e / 4) + ZMod.val ((e % 4 : ℕ) : ZMod 4) = e
  rw [ZMod.val_natCast, Nat.mod_mod]
  omega

theorem turnN_toN {n : ℕ} (t : ℕ) (d : Fin n × ZMod 4) :
    turnN t (toN d) = toN (d.1, d.2 + (t : ZMod 4)) := by
  unfold turnN
  rw [toN_div, toN_mod]
  change 4 * (d.1 : ℕ) + (ZMod.val d.2 + t) % 4 = 4 * (d.1 : ℕ) + ZMod.val (d.2 + (t : ZMod 4))
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

theorem rot_toN {n : ℕ} (d : Fin n × ZMod 4) : toN (rot d) = turnN 1 (toN d) := by
  rw [turnN_toN, rot_apply]; rfl

theorem rot_rot_toN {n : ℕ} (d : Fin n × ZMod 4) : toN (rot (rot d)) = turnN 2 (toN d) := by
  rw [turnN_toN, rot_apply, rot_apply]
  congr 2
  rw [add_assoc]; rfl

variable {i}

theorem edgeOf_toN (d : Fin i.1.1 × ZMod 4) : i.edgeOf (toN d) = i.dartEdge d.1 d.2 := by
  unfold edgeOf dartEdge
  rw [toN_div, toN_mod]

theorem alphaN_toN (hi : i.Valid) (d : Fin i.1.1 × ZMod 4) :
    i.alphaN (toN d) = toN (hi.toMap.α d) := by
  rw [Valid.toMap_α_apply]
  unfold alphaN Valid.alphaFun
  rw [edgeOf_toN, toN_div, toN_mk]
  congr 1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := hi.length_rotation (hi.other_lt (v := (d.1 : ℕ)) (hi.dartEdge_lt d.1.2 d.2))
  have h2 := List.idxOf_lt_length_of_mem (hi.mem_rotation_other d.1.2 d.2)
  omega

theorem psiInvN_toN (hi : i.Valid) (d : Fin i.1.1 × ZMod 4) :
    i.psiInvN (toN d) = toN (hi.toMap.ψ⁻¹ d) := by
  unfold psiInvN
  rw [alphaN_toN hi, turnN_toN, Map.ψ_inv_apply]
  congr 1

theorem ofN_toN {n : ℕ} (d : Fin n × ZMod 4) : ofN (toN d) (toN_lt d) = d :=
  toN_injective (toN_ofN _ _)

/- **Relaxation on numbered darts.** If the predecessors of each numbered dart are the numbers of
its predecessors for a step relation on darts, then relaxation from the number of `d₁` flags the
number of `e` exactly when `e` is reached from `d₁`. -/
theorem closure_toN_iff {n : ℕ} (preds : ℕ → List ℕ) (step : Fin n × ZMod 4 → Fin n × ZMod 4 → Prop)
    (hp : ∀ (e : Fin n × ZMod 4) (x : ℕ), x < 4 * n → (x ∈ preds (toN e) ↔
      ∃ d, x = toN d ∧ step d e)) (d₁ e : Fin n × ZMod 4) :
    (closure (4 * n) preds (toN d₁)).getD (toN e) false = true ↔
      Relation.ReflTransGen step d₁ e := by
  rw [closure_iff (toN_lt d₁) (toN_lt e)]
  constructor
  · intro h
    have key : ∀ y, Relation.ReflTransGen (fun d e => d < 4 * n ∧ d ∈ preds e) (toN d₁) y →
        ∀ hy : y < 4 * n, Relation.ReflTransGen step d₁ (ofN y hy) := by
      intro y h
      induction h with
      | refl => intro _; rw [ofN_toN]
      | @tail x z _ hxy ih =>
        intro hy
        obtain ⟨hx, hmem⟩ := hxy
        have hmem' : x ∈ preds (toN (ofN z hy)) := by rw [toN_ofN]; exact hmem
        obtain ⟨d, rfl, hd⟩ := (hp (ofN z hy) x hx).1 hmem'
        have := ih hx
        rw [ofN_toN] at this
        exact this.tail hd
    have := key _ h (toN_lt e)
    rwa [ofN_toN] at this
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hde ih =>
      exact ih.tail ⟨toN_lt _, (hp _ _ (toN_lt _)).2 ⟨_, rfl, hde⟩⟩

variable (hi : i.Valid)

theorem rot_rot_rot_rot' (d : Fin i.1.1 × ZMod 4) : rot (rot d) = rot⁻¹ (rot⁻¹ d) := by
  rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_eq_iff_eq, rot_rot_rot_rot]

theorem genStep_iff (T : Finset (Fin i.1.1 × ZMod 4)) (d e : Fin i.1.1 × ZMod 4) :
    hi.toMap.genStep T d e ↔
      d = hi.toMap.ψ⁻¹ e ∨ (d = rot (rot e) ∧ (e ∈ T ∨ rot (rot e) ∈ T)) := by
  unfold Map.genStep
  constructor
  · rintro (rfl | ⟨rfl, h⟩)
    · left; simp
    · right
      refine ⟨(rot_rot_rot_rot d).symm, ?_⟩
      rw [rot_rot_rot_rot]
      exact h.symm
  · rintro (rfl | ⟨rfl, h⟩)
    · left; simp
    · right
      refine ⟨(rot_rot_rot_rot e).symm, ?_⟩
      rw [rot_rot_rot_rot]
      exact h.symm

/-! ### The colouring -/

theorem low_or (e : Fin i.1.1 × ZMod 4) : e ∈ (Map.lowDarts : Finset (Fin i.1.1 × ZMod 4)) ∨
    rot (rot e) ∈ (Map.lowDarts : Finset (Fin i.1.1 × ZMod 4)) := by
  obtain ⟨v, j⟩ := e
  simp only [Map.lowDarts, Finset.mem_filter, Finset.mem_univ, true_and,
    rot_apply]
  clear v
  revert j; decide

theorem colN_iff (hle : i.1.1 ≤ i.2.length) (hn : 0 < i.1.1) (e : Fin i.1.1 × ZMod 4) :
    i.colN (toN e) = true ↔ hi.toMap.H (⟨0, hn⟩, 0) e := by
  unfold colN colourFlags
  rw [min_eq_left hle]
  change (closure (4 * i.1.1) i.predsH (toN ((⟨0, hn⟩, 0) : Fin i.1.1 × ZMod 4))).getD (toN e) false
    = true ↔ _
  rw [closure_toN_iff i.predsH (hi.toMap.genStep Map.lowDarts), Map.H, Map.gen_iff_reach]
  intro e x _
  simp only [i.genStep_iff hi]
  unfold predsH
  rw [psiInvN_toN hi, ← rot_rot_toN]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr ⟨rfl, i.low_or e⟩⟩
  · rintro ⟨d, rfl, rfl | ⟨rfl, -⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/- **The computed colouring.** -/
noncomputable def colouring (hle : i.1.1 ≤ i.2.length) (hn : 0 < i.1.1) (hC : hi.toMap.Connected)
    (hP : hi.toMap.IsPlane) : hi.toMap.Colouring := by
  refine ⟨fun d => i.colN (toN d), fun d => ?_, fun d => ?_⟩ <;>
  · obtain ⟨col0, hα, hrot, hH⟩ := hi.toMap.exists_faceColouring hC hP (⟨0, hn⟩, 0)
    have key : ∀ e, i.colN (toN e) = decide (col0 (⟨0, hn⟩, 0) = col0 e) := by
      intro e
      rw [Bool.eq_iff_iff, i.colN_iff hi hle hn, decide_eq_true_eq, hH]
    rw [key, key]
    first | rw [hα] | rw [hrot]
    cases col0 (⟨0, hn⟩, 0) <;> cases col0 d <;> rfl

theorem toN_zero' (v : Fin i.1.1) : toN ((v, 0) : Fin i.1.1 × ZMod 4) = 4 * v := by
  change 4 * (v : ℕ) + ZMod.val (0 : ZMod 4) = 4 * v
  rw [ZMod.val_zero, add_zero]

theorem toN_one' (v : Fin i.1.1) : toN ((v, 1) : Fin i.1.1 × ZMod 4) = 4 * v + 1 := by
  change 4 * (v : ℕ) + ZMod.val ((1 : ℕ) : ZMod 4) = 4 * v + 1
  rw [ZMod.val_natCast]

theorem dartEdge_natCast (v t : ℕ) : i.dartEdge v (t : ZMod 4) = i.rotE v t := by
  unfold dartEdge rotE
  congr 1

section Computed

variable (hle : i.1.1 ≤ i.2.length) (hn : 0 < i.1.1) (hC : hi.toMap.Connected)
  (hP : hi.toMap.IsPlane)

theorem colouring_col (d : Fin i.1.1 × ZMod 4) :
    (i.colouring hi hle hn hC hP).col d = i.colN (toN d) := rfl

theorem blackLowN_eq (v : Fin i.1.1) :
    i.blackLowN v = toN ((i.colouring hi hle hn hC hP).blackLow v) := by
  unfold blackLowN Map.Colouring.blackLow
  rw [colouring_col, toN_zero']
  split_ifs
  · rw [toN_zero']
  · rw [toN_one']

theorem wl_eq (v : Fin i.1.1) :
    hi.wl (i.colouring hi hle hn hC hP) v = ((i.wlN v : ℕ) : ZMod 4) := by
  unfold wlN Valid.wl Map.Colouring.whiteLow
  rw [colouring_col, toN_zero']
  split_ifs
  · exact Nat.cast_one.symm
  · exact Nat.cast_zero.symm

end Computed

/-! ### Fractions and costs -/

/- The value of a numerator–denominator pair. -/
def valF (x : ℕ × ℕ) : ℚ := (x.1 : ℚ) / x.2

theorem valF_addF {x y : ℕ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    valF (addF x y) = valF x + valF y := by
  unfold valF addF
  push_cast
  field_simp

theorem addF_den {x y : ℕ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) : (addF x y).2 ≠ 0 :=
  Nat.mul_ne_zero hx hy

theorem ltF_iff {x y : ℕ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    ltF x y = true ↔ valF x < valF y := by
  unfold ltF valF
  rw [decide_eq_true_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem pairCostF_den (hw : i.1.WellFormed) (v e f : ℕ) : (i.pairCostF v e f).2 ≠ 0 := by
  unfold pairCostF
  split
  · rename_i c hc
    have := hw.2.2.1 c (List.mem_of_find?_eq_some hc)
    omega
  · exact one_ne_zero

theorem valF_pairCostF (v e f : ℕ) : valF (i.pairCostF v e f) = (i.1.pairCost v e f : ℚ) := by
  unfold pairCostF TurningCostInstance.pairCost valF
  simp only [Bool.decide_and, Bool.decide_or]
  split
  · next c h => rw [h]; simp
  · next h => rw [h]; simp

section Costs

variable (hle : i.1.1 ≤ i.2.length) (hn : 0 < i.1.1)
  (hC : hi.toMap.Connected) (hP : hi.toMap.IsPlane)

theorem costs_dEdge (v : Fin i.1.1) (a b : ℕ) :
    (i.1.costs v s(hi.dEdge (v, (a : ZMod 4)), hi.dEdge (v, (b : ZMod 4))) : ℚ) =
      valF (i.pairCostF v (i.rotE v a) (i.rotE v b)) := by
  rw [valF_pairCostF]
  unfold TurningCostInstance.costs
  rw [Sym2.lift_mk]
  simp only [Valid.dEdge_val, dartEdge_natCast]

theorem wl_add (v : Fin i.1.1) (t : ℕ) :
    hi.wl (i.colouring hi hle hn hC hP) v + (t : ZMod 4) = ((i.wlN v + t : ℕ) : ZMod 4) := by
  rw [wl_eq, Nat.cast_add]

theorem costIn_eq (hw : i.1.WellFormed) (v : Fin i.1.1) :
    hi.costIn (i.colouring hi hle hn hC hP) v = valF (i.costInF v) := by
  unfold Valid.costIn Valid.pairsS costInF
  rw [ite_eq_left (Finset.mem_univ v)]
  have hne : s(hi.dEdge (v, hi.wl (i.colouring hi hle hn hC hP) v),
      hi.dEdge (v, hi.wl (i.colouring hi hle hn hC hP) v + 1)) ≠
      s(hi.dEdge (v, hi.wl (i.colouring hi hle hn hC hP) v + 2),
          hi.dEdge (v, hi.wl (i.colouring hi hle hn hC hP) v + 3)) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hi.dEdge_ne (zmod4_ne_add_two _) h1
    · exact hi.dEdge_ne (zmod4_ne_add_three _) h1
  rw [Finset.sum_pair hne, valF_addF (i.pairCostF_den hw _ _ _) (i.pairCostF_den hw _ _ _)]
  have e0 : hi.wl (i.colouring hi hle hn hC hP) v = ((i.wlN v + 0 : ℕ) : ZMod 4) := by
    rw [← wl_add hi hle hn hC hP v 0]; simp
  have e1 : hi.wl (i.colouring hi hle hn hC hP) v + 1 = ((i.wlN v + 1 : ℕ) : ZMod 4) := by
    rw [← wl_add hi hle hn hC hP v 1]; simp
  have e2 : hi.wl (i.colouring hi hle hn hC hP) v + 2 = ((i.wlN v + 2 : ℕ) : ZMod 4) := by
    rw [← wl_add hi hle hn hC hP v 2]; simp
  have e3 : hi.wl (i.colouring hi hle hn hC hP) v + 3 = ((i.wlN v + 3 : ℕ) : ZMod 4) := by
    rw [← wl_add hi hle hn hC hP v 3]; simp
  rw [e1, e2, e3, e0, costs_dEdge, costs_dEdge, Nat.add_zero]

theorem costOut_eq (hw : i.1.WellFormed) (v : Fin i.1.1) :
    hi.costOut (i.colouring hi hle hn hC hP) v = valF (i.costOutF v) := by
  unfold Valid.costOut Valid.pairsS costOutF
  rw [ite_eq_right (Finset.notMem_empty v)]
  have hne : s(hi.dEdge (v, hi.wl (i.colouring hi hle hn hC hP) v),
      hi.dEdge (v, hi.wl (i.colouring hi hle hn hC hP) v + 3)) ≠
      s(hi.dEdge (v, hi.wl (i.colouring hi hle hn hC hP) v + 2),
          hi.dEdge (v, hi.wl (i.colouring hi hle hn hC hP) v + 1)) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hi.dEdge_ne (zmod4_ne_add_two _) h1
    · exact hi.dEdge_ne (zmod4_ne_add_one _) h1
  rw [Finset.sum_pair hne, valF_addF (i.pairCostF_den hw _ _ _) (i.pairCostF_den hw _ _ _)]
  have e0 : hi.wl (i.colouring hi hle hn hC hP) v = ((i.wlN v + 0 : ℕ) : ZMod 4) := by
    rw [← wl_add hi hle hn hC hP v 0]; simp
  have e1 : hi.wl (i.colouring hi hle hn hC hP) v + 1 = ((i.wlN v + 1 : ℕ) : ZMod 4) := by
    rw [← wl_add hi hle hn hC hP v 1]; simp
  have e2 : hi.wl (i.colouring hi hle hn hC hP) v + 2 = ((i.wlN v + 2 : ℕ) : ZMod 4) := by
    rw [← wl_add hi hle hn hC hP v 2]; simp
  have e3 : hi.wl (i.colouring hi hle hn hC hP) v + 3 = ((i.wlN v + 3 : ℕ) : ZMod 4) := by
    rw [← wl_add hi hle hn hC hP v 3]; simp
  rw [e1, e2, e3, e0, costs_dEdge, costs_dEdge, Nat.add_zero]

end Costs

section Order

variable (hw : i.1.WellFormed) (hle : i.1.1 ≤ i.2.length) (hn : 0 < i.1.1)
  (hC : hi.toMap.Connected) (hP : hi.toMap.IsPlane)

theorem costInF_den (hw : i.1.WellFormed) (v : ℕ) : (i.costInF v).2 ≠ 0 :=
  addF_den (i.pairCostF_den hw _ _ _) (i.pairCostF_den hw _ _ _)

theorem costOutF_den (hw : i.1.WellFormed) (v : ℕ) : (i.costOutF v).2 ≠ 0 :=
  addF_den (i.pairCostF_den hw _ _ _) (i.pairCostF_den hw _ _ _)

include hw in
theorem keyLt_iff (u v : Fin i.1.1) :
    i.keyLt u v = true ↔
      Valid.toKeyed hi (i.colouring hi hle hn hC hP) u <
        Valid.toKeyed hi (i.colouring hi hle hn hC hP) v := by
  rw [Valid.lt_iff_key]
  unfold Valid.key
  rw [Prod.Lex.toLex_lt_toLex]
  unfold Valid.weight Valid.toKeyed
  simp only [costIn_eq hi hle hn hC hP hw, costOut_eq hi hle hn hC hP hw]
  unfold keyLt
  have hA := addF_den (i.costInF_den hw u) (i.costOutF_den hw v)
  have hB := addF_den (i.costInF_den hw v) (i.costOutF_den hw u)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [ltF_iff hA hB, valF_addF (i.costInF_den hw u) (i.costOutF_den hw v),
    valF_addF (i.costInF_den hw v) (i.costOutF_den hw u)]
  have hBA : ltF (addF (i.costInF v) (i.costOutF u)) (addF (i.costInF u) (i.costOutF v)) = false ↔
      ¬ (valF (i.costInF v) + valF (i.costOutF u) < valF (i.costInF u) + valF (i.costOutF v)) := by
    rw [Bool.eq_false_iff, ne_eq, ltF_iff hB hA,
        valF_addF (i.costInF_den hw v) (i.costOutF_den hw u),
      valF_addF (i.costInF_den hw u) (i.costOutF_den hw v)]
  rw [hBA]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · left; linarith
    · by_cases h3 : valF (i.costInF u) + valF (i.costOutF v) < valF (i.costInF v)
        + valF (i.costOutF u)
      · left; linarith
      · right; exact ⟨by linarith, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · left; linarith
    · right; exact ⟨by linarith, h2⟩

end Order

section Kruskal

variable (hw : i.1.WellFormed) (hle : i.1.1 ≤ i.2.length) (hn : 0 < i.1.1)
  (hC : hi.toMap.Connected) (hP : hi.toMap.IsPlane)

theorem blackLow_fst (K : hi.toMap.Colouring) (u : Fin i.1.1) : (K.blackLow u).1 = u := by
  unfold Map.Colouring.blackLow; split_ifs <;> rfl

include hw in
theorem inTB_iff (v : Fin i.1.1) (e : Fin i.1.1 × ZMod 4) :
    i.inTB v (toN e) = true ↔ e ∈ (i.colouring hi hle hn hC hP).TB
      (hi.lighter (i.colouring hi hle hn hC hP) v) := by
  unfold inTB
  rw [toN_div]
  have hb := blackLowN_eq hi hle hn hC hP e.1
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hb, keyLt_iff hi hw hle hn hC hP]
  unfold Map.Colouring.TB
  rw [Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, (Valid.mem_lighter hi _ _ _).2 h2, (toN_injective h1).symm⟩
  · rintro ⟨u, hu, rfl⟩
    rw [blackLow_fst]
    exact ⟨rfl, (Valid.mem_lighter hi _ _ _).1 hu⟩

include hw in
theorem inKruskal_iff (v : Fin i.1.1) :
    i.inKruskal v = true ↔ v ∈ hi.kruskalTree (i.colouring hi hle hn hC hP) := by
  set K := i.colouring hi hle hn hC hP
  rw [Valid.mem_kruskalTree, Map.gen_iff_reach]
  unfold inKruskal
  rw [min_eq_left hle, blackLowN_eq hi hle hn hC hP v, ← rot_rot_toN,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  refine not_congr (closure_toN_iff (i.predsT v) _ ?_ _ _)
  intro e x _
  simp only [i.genStep_iff hi]
  unfold predsT
  rw [psiInvN_toN hi, ← rot_rot_toN]
  have h1 := i.inTB_iff hi hw hle hn hC hP v e
  have h2 := i.inTB_iff hi hw hle hn hC hP v (rot (rot e))
  by_cases hc : i.inTB v (toN e) = true ∨ i.inTB v (toN (rot (rot e))) = true
  · have hc' : (i.inTB v (toN e) || i.inTB v (toN (rot (rot e)))) = true := by
      simpa only [Bool.or_eq_true] using hc
    rw [ite_eq_left hc']
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, rfl, Or.inl rfl⟩
      · refine ⟨_, rfl, Or.inr ⟨rfl, ?_⟩⟩
        rcases hc with hc | hc
        · exact Or.inl (h1.1 hc)
        · exact Or.inr (h2.1 hc)
    · rintro ⟨d, rfl, rfl | ⟨rfl, -⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  · have hc' : ¬ (i.inTB v (toN e) || i.inTB v (toN (rot (rot e)))) = true := by
      simpa only [Bool.or_eq_true] using hc
    rw [ite_eq_right hc']
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro rfl; exact ⟨_, rfl, Or.inl rfl⟩
    · rintro ⟨d, rfl, rfl | ⟨rfl, hd⟩⟩
      · rfl
      · exfalso
        rcases hd with hd | hd
        · exact hc (Or.inl (h1.2 hd))
        · exact hc (Or.inr (h2.2 hd))

end Kruskal

/-! ### The cost check and the decider -/

theorem sum_map_range (f : ℕ → ℚ) : ∀ n, ((List.range n).map f).sum = ∑ v ∈ Finset.range n, f v
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n,
      Finset.sum_range_succ]
    simp

theorem foldl_addF (c : ℕ → ℕ × ℕ) (hc : ∀ v, (c v).2 ≠ 0) : ∀ (l : List ℕ) (s : ℕ × ℕ),
    s.2 ≠ 0 → (l.foldl (fun s v => addF s (c v)) s).2 ≠ 0 ∧
      valF (l.foldl (fun s v => addF s (c v)) s) = valF s + (l.map fun v => valF (c v)).sum
  | [], s, hs => ⟨hs, by simp⟩
  | v :: l, s, hs => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    obtain ⟨h1, h2⟩ := foldl_addF c hc l (addF s (c v)) (addF_den hs (hc v))
    refine ⟨h1, ?_⟩
    rw [h2, valF_addF hs (hc v)]
    ring

include hi in
theorem costCheck_iff (hw : i.1.WellFormed) (hle : i.1.1 ≤ i.2.length) (hn : 0 < i.1.1)
    (hC : hi.toMap.Connected) (hP : hi.toMap.IsPlane) :
    i.costCheck = true ↔
      ∑ v, hi.costOut (i.colouring hi hle hn hC hP) v +
        ∑ v ∈ hi.kruskalTree (i.colouring hi hle hn hC hP),
            hi.weight (i.colouring hi hle hn hC hP) v ≤
        (i.1.bound : ℚ) := by
  set c : ℕ → ℕ × ℕ := fun v => if i.inKruskal v then i.costInF v else i.costOutF v
  have hc : ∀ v, (c v).2 ≠ 0 := by
    intro v
    simp only [c]
    split
    · exact i.costInF_den hw v
    · exact i.costOutF_den hw v
  obtain ⟨hden, hval⟩ := foldl_addF c hc i.verts (0, 1) one_ne_zero
  have htree : i.treeCostF = i.verts.foldl (fun s v => addF s (c v)) (0, 1) := rfl
  have hsum : valF i.treeCostF = ∑ v, hi.costOut (i.colouring hi hle hn hC hP) v
      + ∑ v ∈ hi.kruskalTree (i.colouring hi hle hn hC hP),
          hi.weight (i.colouring hi hle hn hC hP) v := by
    rw [htree, hval, i.verts_eq hle, sum_map_range,
      ← Fin.sum_univ_eq_sum_range (fun v => valF (c v))]
    rw [show valF (0, 1) = 0 by simp [valF], zero_add,
      ← Finset.univ_inter (hi.kruskalTree (i.colouring hi hle hn hC hP)),
      ← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [c]
    by_cases hv : v ∈ hi.kruskalTree (i.colouring hi hle hn hC hP)
    · rw [ite_eq_left ((i.inKruskal_iff hi hw hle hn hC hP v).2 hv), ite_eq_left hv]
      unfold Valid.weight
      rw [costIn_eq hi hle hn hC hP hw, costOut_eq hi hle hn hC hP hw]
      ring
    · have hk : ¬ i.inKruskal v = true := fun h => hv ((i.inKruskal_iff hi hw hle hn hC hP v).1 h)
      rw [ite_eq_right hk, ite_eq_right hv, costOut_eq hi hle hn hC hP hw, add_zero]
  unfold costCheck
  rw [decide_eq_true_eq, ← hsum]
  have hb : 0 < i.1.2.2.2.2 := hw.2.2.2
  have hD : 0 < i.treeCostF.2 := Nat.pos_of_ne_zero (by rw [htree]; exact hden)
  unfold valF TurningCostInstance.bound
  rw [NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    div_le_div_iff₀ (by exact_mod_cast hD) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

open Classical in
/-- **The explicit decider decides the plane A-trail turning-cost problem.** For every instance,
the decider returns `true` exactly when the instance is a yes-instance.

Source: derived here. -/
theorem decider_eq : i.decider = decide i.IsYes := by
  unfold decider
  by_cases hs : i.structCheck = true
  · obtain ⟨hw, hcp, h4⟩ := i.structCheck_iff.1 hs
    obtain ⟨hrot, hm, ⟨hev, hconn⟩, heuler⟩ := hcp
    have hi : i.Valid := ⟨hw.1, hrot, h4⟩
    have hle := i.le_length_of_fourRegular h4
    have hn : 0 < i.1.1 := by have := hi.edge_lt hm; omega
    have hC := hi.connected hconn
    have hP := hi.isPlane heuler
    rw [hs, Bool.true_and, Bool.eq_iff_iff, i.costCheck_iff hi hw hle hn hC hP, decide_eq_true_eq,
      Valid.isYes_iff hi (i.colouring hi hle hn hC hP)]
    exact ⟨fun h => ⟨hw, ⟨hrot, hm, ⟨hev, hconn⟩, heuler⟩, h⟩, fun h => h.2.2⟩
  · have hy : ¬ i.IsYes := fun ⟨hw, _, hcp, h4, _⟩ => hs (i.structCheck_iff.2 ⟨hw, hcp, h4⟩)
    rw [Bool.eq_false_iff.2 hs, Bool.false_and]
    exact (decide_eq_false hy).symm

end PlaneTurningCostInstance

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
