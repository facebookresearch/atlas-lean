/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/cfmap.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.CfMap
public import MathlibExt.Combinatorics.FourColor.GeometryLemmas
public import MathlibExt.Combinatorics.FourColor.PatchLemmas
import Mathlib.Tactic.IntervalCases

/-!
# Lemmas on configuration maps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`cfmap.v`): the lemmas about the ring of a pointed map (`cpring`), the hypermap constructions
`ecpR`, `ecpA`, `ecpU`, `ecpN`, `ecpK`, `ecpY`, `ecpH` and the maps `cpmap cp` of construction
programs. The definitions are in `MathlibExt.Combinatorics.FourColor.CfMap`.

## Main results

* `Hypermap.cpring_def`, `Hypermap.head_cpring`, `Hypermap.size_cpring`: the ring of a pointed map.
* `Hypermap.cpring_ecpR`: the rotation step rotates the ring.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Function

/-! ### Orbit lists -/

/-- An orbit list is the list of iterates `f^[i] x`, `i < minimalPeriod f x`. -/
theorem length_orbitList {α : Type*} (f : α → α) (x : α) :
    (orbitList f x).length = minimalPeriod f x := by
  simp [orbitList]

theorem getElem_orbitList {α : Type*} (f : α → α) (x : α) (i : ℕ)
    (hi : i < (orbitList f x).length) : (orbitList f x)[i] = f^[i] x := by
  simp [orbitList]

/-- The orbit list of a periodic point is a cycle of `f`. -/
theorem cyclePath_orbitList {α : Type*} {f : α → α} {x : α} (hx : x ∈ periodicPts f) :
    CyclePath (fun a b => f a = b) (orbitList f x) := by
  obtain ⟨m, hm⟩ : ∃ m, minimalPeriod f x = m + 1 :=
    ⟨minimalPeriod f x - 1, by have := minimalPeriod_pos_of_mem_periodicPts hx; omega⟩
  have hform : orbitList f x = x :: (List.range m).map fun i => f^[i + 1] x := by
    rw [orbitList, hm, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  rw [hform]
  have hchain : x :: ((List.range m).map fun i => f^[i + 1] x) ++ [x] =
      (List.range (m + 2)).map fun i => f^[i] x := by
    rw [List.range_succ, List.map_append, ← hm, ← hform, orbitList]
    simp [iterate_minimalPeriod]
  change List.IsChain _ (x :: ((List.range m).map fun i => f^[i + 1] x) ++ [x])
  rw [hchain, List.isChain_map, List.isChain_range_succ]
  intro k _
  exact (iterate_succ_apply' f k x).symm

theorem nodup_orbitList {α : Type*} (f : α → α) (x : α) : (orbitList f x).Nodup := by
  refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (List.mem_range.mp hi)
    (List.mem_range.mp hj)).mp h

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

theorem mem_periodicPts_node (x : G.Dart) : x ∈ periodicPts G.node :=
  ⟨orderOf G.nodePerm, orderOf_pos _, by
    change G.node^[_] x = x
    rw [← nodePerm_pow_apply, pow_orderOf_eq_one]; rfl⟩

theorem minimalPeriod_node_pos : 0 < minimalPeriod G.node x₀ :=
  minimalPeriod_pos_of_mem_periodicPts (G.mem_periodicPts_node x₀)

theorem minimalPeriod_node_iterate (n : ℕ) :
    minimalPeriod G.node (G.node^[n] x₀) = minimalPeriod G.node x₀ :=
  minimalPeriod_apply_iterate (G.mem_periodicPts_node x₀) n

theorem node_iterate_minimalPeriod : G.node^[minimalPeriod G.node x₀] x₀ = x₀ :=
  iterate_minimalPeriod

theorem cnode_iff_exists_iterate {x y : G.Dart} : G.cnode x y ↔ ∃ n : ℕ, G.node^[n] x = y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := G.nodePerm) h
    exact ⟨n, by rw [← hn, nodePerm_pow_apply]⟩
  · rintro ⟨n, rfl⟩
    exact sameCycle_of_pow_eq n (by rw [nodePerm_pow_apply])

/-! ### The ring of a pointed map -/

/-- **The ring as a list of iterates.** With $n$ the order of $x_0$ under `node`,
`cpring x₀ = [node^[n+1-k] x₀ | k < n]`. -/
theorem cpring_eq_map :
    G.cpring x₀ = (List.range (minimalPeriod G.node x₀)).map
      fun k => G.node^[minimalPeriod G.node x₀ + 1 - k] x₀ := by
  set n := minimalPeriod G.node x₀ with hn
  have hL : minimalPeriod G.node (G.node (G.node x₀)) = n :=
    G.minimalPeriod_node_iterate x₀ 2
  apply List.ext_getElem
  · simp [cpring, length_orbitList, hL]
  intro k h1 h2
  have hk : k < n := by simpa using h2
  simp only [cpring, List.getElem_reverse, getElem_orbitList, List.getElem_map,
    List.getElem_range, length_orbitList, hL]
  rw [show G.node (G.node x₀) = G.node^[2] x₀ from rfl, ← iterate_add_apply]
  congr 1
  omega

/-- **Size of the ring** (Gonthier's `size_cpring`): `(cpring x₀).length` is the order of
`x₀` under `node`. -/
theorem size_cpring : (G.cpring x₀).length = minimalPeriod G.node x₀ := by
  rw [cpring_eq_map]; simp

theorem getElem_cpring (k : ℕ) (hk : k < (G.cpring x₀).length) :
    (G.cpring x₀)[k] = G.node^[minimalPeriod G.node x₀ + 1 - k] x₀ := by
  simp [cpring_eq_map]

/-- **The ring has no repetitions** (Gonthier's `cpring_uniq`). -/
theorem cpring_uniq : (G.cpring x₀).Nodup := by
  rw [cpring, List.nodup_reverse]
  exact nodup_orbitList _ _

/-- **The ring is a node cycle** (Gonthier's `cycle_rev_cpring`): the reversed ring
`reverse (cpring x₀)` is a cycle of `node`. -/
theorem cycle_rev_cpring : CyclePath (fun a b => G.node a = b) (G.cpring x₀).reverse := by
  rw [cpring, List.reverse_reverse]
  exact cyclePath_orbitList (G.mem_periodicPts_node _)

/-- Gonthier's `ucycle_rev_cpring`: the reversed ring is a duplicate-free node cycle. -/
theorem ucycle_rev_cpring : UCycle (fun a b => G.node a = b) (G.cpring x₀).reverse :=
  ⟨G.cycle_rev_cpring x₀, List.nodup_reverse.mpr (G.cpring_uniq x₀)⟩

/-- **Members of the ring** (Gonthier's `mem_cpring`): `x ∈ cpring x₀ ↔ cnode x₀ x`. -/
theorem mem_cpring (x : G.Dart) : x ∈ G.cpring x₀ ↔ G.cnode x₀ x := by
  have hcyc := G.cycle_rev_cpring x₀
  rw [cpring, List.reverse_reverse] at hcyc
  have hhead : G.node (G.node x₀) ∈ orbitList G.node (G.node (G.node x₀)) := by
    have hpos := G.minimalPeriod_node_pos (G.node (G.node x₀))
    rw [List.mem_iff_getElem]
    exact ⟨0, by rw [length_orbitList]; exact hpos, by rw [getElem_orbitList]; rfl⟩
  rw [cpring, List.mem_reverse, ← sameCycle_iff_mem_of_cyclePath (σ := G.nodePerm) hcyc hhead]
  change G.cnode _ _ ↔ _
  rw [cnode_node_left, cnode_node_left]

/-- Gonthier's `size_proper_cpring`: the ring is proper, `x₀ ≠ node x₀`, if and only if it has
more than one dart. -/
theorem size_proper_cpring : G.ProperCpring x₀ ↔ 1 < (G.cpring x₀).length := by
  rw [size_cpring, ProperCpring]
  have hpos := G.minimalPeriod_node_pos x₀
  constructor
  · intro h
    by_contra hle
    have h1 : minimalPeriod G.node x₀ = 1 := by omega
    exact h (minimalPeriod_eq_one_iff_isFixedPt.mp h1).symm
  · intro h hx
    have := minimalPeriod_eq_one_iff_isFixedPt.mpr hx.symm
    omega

/-- Gonthier's `size_long_cpring`: the ring is long, `face (edge x₀) ≠ node x₀`, if and only if
it has more than two darts. -/
theorem size_long_cpring : G.LongCpring x₀ ↔ 2 < (G.cpring x₀).length := by
  rw [size_cpring, LongCpring]
  have hpos := G.minimalPeriod_node_pos x₀
  have hiff : G.face (G.edge x₀) = G.node x₀ ↔ IsPeriodicPt G.node 2 x₀ := by
    constructor
    · intro h
      change G.node (G.node x₀) = x₀
      rw [← h, G.node_face_edge]
    · intro h
      apply G.node_injective
      rw [G.node_face_edge]
      exact h.symm
  rw [Ne, hiff, isPeriodicPt_iff_minimalPeriod_dvd]
  constructor
  · intro h
    by_contra hle
    rcases (show minimalPeriod G.node x₀ = 1 ∨ minimalPeriod G.node x₀ = 2 by omega) with
      h1 | h1 <;> exact h (by simp [h1])
  · intro h hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega

/-- **Characterizing the ring** (Gonthier's `cpring_def`): if `p` starts with `node x₀` and
`reverse p` is a duplicate-free node cycle, then `cpring x₀ = p`. -/
theorem cpring_def {p : List G.Dart} (hp : p.head? = some (G.node x₀))
    (hc : UCycle (fun a b => G.node a = b) p.reverse) : G.cpring x₀ = p := by
  obtain ⟨hcyc, hnd⟩ := hc
  have hp0 : 0 < p.length := by
    rcases p with _ | ⟨a, p⟩
    · simp at hp
    · simp
  obtain ⟨y, q', hyq⟩ : ∃ y q', p.reverse = y :: q' := by
    rcases hq' : p.reverse with _ | ⟨y, q'⟩
    · have := congrArg List.length hq'
      simp only [List.length_reverse, List.length_nil] at this
      omega
    · exact ⟨y, q', rfl⟩
  rw [hyq] at hcyc hnd
  have hget : ∀ i (hi : i < q'.length + 1), (y :: q')[i]'(by simpa using hi) = G.node^[i] y :=
    hcyc.getElem
  have hlast : (y :: q')[q'.length]'(by simp) = G.node x₀ := by
    have h1 : (y :: q') = p.reverse := hyq.symm
    have h2 : p[0]'hp0 = G.node x₀ := by
      rcases p with _ | ⟨a, p⟩
      · simp at hp0
      · simpa using hp
    have h3 : (p.reverse)[q'.length]'(by rw [← h1]; simp) = p[0]'hp0 := by
      rw [List.getElem_reverse]
      congr 1
      have : (y :: q').length = p.length := by rw [h1, List.length_reverse]
      simp at this
      omega
    rw [← h2, ← h3]
    congr 1
  have hy : y = G.node (G.node x₀) := by
    have h1 := hcyc.iterate_length
    rw [iterate_succ_apply', ← hget q'.length (by omega), hlast] at h1
    exact h1.symm
  -- the length of the cycle is the order of `y`
  have hper : minimalPeriod G.node y = q'.length + 1 := by
    have hP : IsPeriodicPt G.node (q'.length + 1) y := hcyc.iterate_length
    have hdvd := hP.minimalPeriod_dvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    have hlt : minimalPeriod G.node y < q'.length + 1 := lt_of_le_of_ne hle hne
    have h0 := hget 0 (by omega)
    have h1 := hget (minimalPeriod G.node y) hlt
    rw [iterate_minimalPeriod] at h1
    have hpos := G.minimalPeriod_node_pos y
    have := (List.Nodup.getElem_inj_iff hnd).mp (h0.trans h1.symm)
    omega
  have hnper : minimalPeriod G.node x₀ = q'.length + 1 := by
    rw [← hper, hy]
    exact (G.minimalPeriod_node_iterate x₀ 2).symm
  have hplen : p.length = q'.length + 1 := by
    have : (y :: q').length = p.length := by rw [← hyq, List.length_reverse]
    simp at this
    omega
  apply List.ext_getElem
  · rw [size_cpring, hnper, hplen]
  intro k h1 h2
  rw [getElem_cpring, hnper]
  have hpk : p[k] = (p.reverse)[q'.length - k]'(by simp; omega) := by
    rw [List.getElem_reverse]
    congr 1
    omega
  rw [hpk]
  have : (p.reverse)[q'.length - k]'(by simp; omega) =
      (y :: q')[q'.length - k]'(by simp only [List.length_cons]; omega) :=
    List.getElem_of_eq hyq _
  rw [this, hget _ (by omega), hy, show G.node (G.node x₀) = G.node^[2] x₀ from rfl,
    ← iterate_add_apply]
  congr 1
  omega

/-- **The head of the ring** (Gonthier's `head_cpring`): `cpring x₀ = node x₀ :: tail`. -/
theorem head_cpring : G.cpring x₀ = G.node x₀ :: (G.cpring x₀).tail := by
  have hpos := G.minimalPeriod_node_pos x₀
  have hlen : 0 < (G.cpring x₀).length := by rw [size_cpring]; exact hpos
  have h0 : (G.cpring x₀)[0] = G.node x₀ := by
    rw [getElem_cpring, Nat.sub_zero, iterate_succ_apply', G.node_iterate_minimalPeriod]
  conv_lhs => rw [← List.cons_head_tail (List.ne_nil_of_length_pos hlen)]
  rw [List.head_eq_getElem, h0]

/-- Gonthier's `head_long_cpring`: a long ring starts `node x₀, x₀, face (edge x₀)`. -/
theorem head_long_cpring (h : G.LongCpring x₀) :
    G.cpring x₀ = G.node x₀ :: x₀ :: G.face (G.edge x₀) :: (G.cpring x₀).drop 3 := by
  have hlen := (G.size_long_cpring x₀).mp h
  have hn3 : 2 < minimalPeriod G.node x₀ := by rw [← size_cpring]; exact hlen
  have h0 : (G.cpring x₀)[0] = G.node x₀ := by
    rw [getElem_cpring, Nat.sub_zero, iterate_succ_apply', G.node_iterate_minimalPeriod]
  have h1 : (G.cpring x₀)[1] = x₀ := by
    rw [getElem_cpring, Nat.add_sub_cancel, G.node_iterate_minimalPeriod]
  have h2 : (G.cpring x₀)[2] = G.face (G.edge x₀) := by
    rw [getElem_cpring]
    apply G.node_injective
    rw [G.node_face_edge, ← iterate_succ_apply' G.node, Nat.succ_eq_add_one,
      show minimalPeriod G.node x₀ + 1 - 2 + 1 = minimalPeriod G.node x₀ by omega,
      G.node_iterate_minimalPeriod]
  conv_lhs => rw [← List.drop_zero (l := G.cpring x₀), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  rw [h0, h1, h2]

/-- Gonthier's `head_proper_cpring`: a proper ring starts `node x₀, x₀`. -/
theorem head_proper_cpring (h : G.ProperCpring x₀) :
    G.cpring x₀ = G.node x₀ :: x₀ :: (G.cpring x₀).drop 2 := by
  have hlen := (G.size_proper_cpring x₀).mp h
  have h0 : (G.cpring x₀)[0] = G.node x₀ := by
    rw [getElem_cpring, Nat.sub_zero, iterate_succ_apply', G.node_iterate_minimalPeriod]
  have h1 : (G.cpring x₀)[1] = x₀ := by
    rw [getElem_cpring, Nat.add_sub_cancel, G.node_iterate_minimalPeriod]
  conv_lhs => rw [← List.drop_zero (l := G.cpring x₀), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega)]
  rw [h0, h1]

/-! ### The rotation step -/

/-- `rot n l` is `List.rotate l n` when `n ≤ l.length`. -/
theorem _root_.MetaMathlibExt.FourColor.rot_eq_rotate {α : Type*} {n : ℕ} {l : List α}
    (h : n ≤ l.length) : rot n l = l.rotate n := by
  rcases Nat.lt_or_ge n l.length with h' | h'
  · rw [rot, List.rotate_eq_drop_append_take h'.le]
  · have : n = l.length := le_antisymm h h'
    subst this
    simp [rot]

theorem _root_.MetaMathlibExt.FourColor.mem_rot {α : Type*} (n : ℕ) (l : List α) (a : α) :
    a ∈ rot n l ↔ a ∈ l := by
  rw [rot, List.mem_append, or_comm, ← List.mem_append, List.take_append_drop]

theorem _root_.MetaMathlibExt.FourColor.map_rot {α β : Type*} (f : α → β) (n : ℕ)
    (l : List α) : (rot n l).map f = rot n (l.map f) := by
  simp [rot, List.map_drop, List.map_take]

theorem _root_.MetaMathlibExt.FourColor.length_rot {α : Type*} (n : ℕ) (l : List α) :
    (rot n l).length = l.length := by
  simp only [rot, List.length_append, List.length_drop, List.length_take]
  omega

/-- **The rotation step rotates the ring** (Gonthier's `cpring_ecpR`):
`cpring (ecpR n₀ x₀) = rot n₀ (cpring x₀)`. -/
theorem cpring_ecpR (n₀ : ℕ) :
    (G.ecpR x₀ n₀).map.cpring (G.ecpR x₀ n₀).pt = rot n₀ (G.cpring x₀) := by
  change G.cpring (G.node^[minimalPeriod G.node x₀ - n₀] x₀) = _
  set n := minimalPeriod G.node x₀ with hn
  rcases Nat.lt_or_ge n n₀ with hgt | hle
  · rw [show n - n₀ = 0 by omega, iterate_zero_apply, rot, List.drop_of_length_le
      (by rw [size_cpring]; omega), List.take_of_length_le (by rw [size_cpring]; omega),
      List.nil_append]
  have hn₀ : n₀ ≤ (G.cpring x₀).length := by rw [size_cpring]; exact hle
  rw [rot_eq_rotate hn₀]
  apply List.ext_getElem
  · rw [List.length_rotate, size_cpring, size_cpring, G.minimalPeriod_node_iterate]
  intro k h1 h2
  rw [getElem_cpring, List.getElem_rotate, getElem_cpring, G.minimalPeriod_node_iterate,
    ← iterate_add_apply]
  have hk : k < n := by rw [size_cpring, G.minimalPeriod_node_iterate] at h1; exact h1
  rw [size_cpring, ← hn]
  rw [← iterate_mod_minimalPeriod_eq (n := n + 1 - k + (n - n₀)),
    ← iterate_mod_minimalPeriod_eq (n := n + 1 - (k + n₀) % n), ← hn]
  congr 1
  rcases Nat.lt_or_ge (k + n₀) n with hs | hs
  · rw [Nat.mod_eq_of_lt hs, show n + 1 - k + (n - n₀) = (n + 1 - (k + n₀)) + n by omega,
      Nat.add_mod_right]
  · rw [show (k + n₀) % n = k + n₀ - n by
      rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)]]
    congr 1
    omega

/-- Gonthier's `size_cpring_ecpR`: the rotation step keeps the size of the ring. -/
theorem size_cpring_ecpR (n₀ : ℕ) :
    ((G.ecpR x₀ n₀).map.cpring (G.ecpR x₀ n₀).pt).length = (G.cpring x₀).length := by
  have h := G.cpring_ecpR x₀ n₀
  change G.cpring _ = _ at h
  change (G.cpring _).length = _
  rw [h, length_rot]

/-- Gonthier's `cubic_ecpR`: the rotation step keeps quasicubicity with respect to the reversed
ring. -/
theorem cubic_ecpR (n₀ : ℕ) (h : G.Quasicubic (G.cpring x₀).reverse) :
    (G.ecpR x₀ n₀).map.Quasicubic ((G.ecpR x₀ n₀).map.cpring (G.ecpR x₀ n₀).pt).reverse := by
  intro (x : G.Dart) hx
  have hr := G.cpring_ecpR x₀ n₀
  change G.cpring _ = _ at hr
  refine h x fun hx' => hx ?_
  change x ∈ (G.cpring _).reverse
  rw [List.mem_reverse, hr, mem_rot]
  exact List.mem_reverse.mp hx'

/-- Gonthier's `ecpR1_eq`: the rotation by one points at `face (edge x₀)`. -/
theorem ecpR1_eq : (G.ecpR x₀ 1).pt = G.face (G.edge x₀) := by
  change G.node^[minimalPeriod G.node x₀ - 1] x₀ = _
  apply G.node_injective
  rw [G.node_face_edge, ← iterate_succ_apply' G.node, Nat.succ_eq_add_one,
    show minimalPeriod G.node x₀ - 1 + 1 = minimalPeriod G.node x₀ by
      have := G.minimalPeriod_node_pos x₀; omega,
    G.node_iterate_minimalPeriod]

end Hypermap

/-- The ring of the base map (Gonthier's `cpring0`): `cpring b = [!b, b]`. -/
theorem cpring0 (b : Bool) : cpmap0.cpring b = [!b, b] := by
  refine cpmap0.cpring_def b rfl ⟨?_, ?_⟩
  · cases b
    · change List.IsChain (fun a b => cpmap0.node a = b) [false, true, false]
      decide
    · change List.IsChain (fun a b => cpmap0.node a = b) [true, false, true]
      decide
  · cases b <;> decide

/-! ### Generic facts -/

/-- A point whose `m`-th iterate returns, and no earlier one, has minimal period `m`. -/
theorem minimalPeriod_eq_of_iterate {α : Type*} {f : α → α} {x : α} {m : ℕ} (hm : 0 < m)
    (hper : f^[m] x = x) (hmin : ∀ i, 0 < i → i < m → f^[i] x ≠ x) : minimalPeriod f x = m := by
  have hP : IsPeriodicPt f m x := hper
  have hle := Nat.le_of_dvd hm hP.minimalPeriod_dvd
  have hpos := hP.minimalPeriod_pos hm
  by_contra hne
  exact hmin _ hpos (lt_of_le_of_ne hle hne) iterate_minimalPeriod

theorem card_ecpDart (α : Type) [Fintype α] : Fintype.card (EcpDart α) = Fintype.card α + 2 := by
  rw [Fintype.card_congr (EcpDart.equivOption α), Fintype.card_option, Fintype.card_option]

namespace Hypermap

variable (G : Hypermap) (x₀ : G.Dart)

/-- A connected hypermap has a single `glink` class. -/
theorem eqvGen_glink_of_connected (h : G.Connected) (x y : G.Dart) :
    Relation.EqvGen G.glink x y := by
  have h1 : Nat.card (Quotient (Relation.EqvGen.setoid G.glink)) = 1 := h
  have := (Nat.card_eq_one_iff_unique.mp h1).1
  exact Quotient.exact (Subsingleton.elim (Quotient.mk (Relation.EqvGen.setoid G.glink) x) ⟦y⟧)

/-- A hypermap all of whose darts are `glink`-connected to one dart is connected. -/
theorem connected_of_eqvGen (y₀ : G.Dart) (h : ∀ x, Relation.EqvGen G.glink y₀ x) :
    G.Connected := by
  change G.numComponents = 1
  rw [numComponents, ← nComp_true_eq]
  exact nComp_eq_one trivial fun x _ => h x

theorem cface_of_face_step {H : Hypermap} (f : G.Dart → H.Dart)
    (hstep : ∀ z, H.cface (f z) (f (G.face z))) {x y : G.Dart} (h : G.cface x y) :
    H.cface (f x) (f y) := by
  obtain ⟨k, rfl⟩ := cface_iff_exists_iterate.mp h
  clear h
  induction k with
  | zero => exact cface_refl _ _
  | succ k ih => rw [iterate_succ_apply']; exact cface_trans ih (hstep _)

open EcpDart

/-! ### The `U` step -/

theorem ecpU_node_icp_of_ne {y : G.Dart} (hy : y ≠ G.node x₀) :
    G.ecpUNode x₀ (icp y) = icp (G.node y) := by
  simp [ecpUNode, hy]

theorem ecpU_node_iterate (j : ℕ) (hj : j < minimalPeriod G.node x₀) :
    (G.ecpUNode x₀)^[j + 2] icpX = icp (G.node^[j + 2] x₀) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, iterate_succ_apply', ih (by omega),
      ecpU_node_icp_of_ne, ← iterate_succ_apply' G.node]
    intro h
    rw [iterate_succ_apply'] at h
    have h' := G.node_injective h
    have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := G.node) (x := x₀)
      (m := j + 1) (n := 0) (by omega) (G.minimalPeriod_node_pos x₀)).mp h'
    omega

theorem ecpU_node_iterate_period :
    (G.ecpUNode x₀)^[minimalPeriod G.node x₀ + 2] icpX = icpX := by
  have hpos := G.minimalPeriod_node_pos x₀
  rw [show minimalPeriod G.node x₀ + 2 = (minimalPeriod G.node x₀ - 1 + 2) + 1 by omega,
    iterate_succ_apply', ecpU_node_iterate G x₀ _ (by omega),
    show minimalPeriod G.node x₀ - 1 + 2 = minimalPeriod G.node x₀ + 1 by omega,
    iterate_succ_apply', G.node_iterate_minimalPeriod]
  simp [ecpUNode]

/-- The node orbit of the new reference dart of the `U` step has two more darts. -/
theorem minimalPeriod_ecpU :
    minimalPeriod (G.ecpUNode x₀) icpX = minimalPeriod G.node x₀ + 2 := by
  refine minimalPeriod_eq_of_iterate (by omega) (G.ecpU_node_iterate_period x₀) ?_
  intro i hi hin
  rcases i with _ | _ | j
  · omega
  · simp [ecpUNode]
  · rw [ecpU_node_iterate G x₀ j (by omega)]
    exact nofun

/-- **The ring of the `U` step** (Gonthier's `cpring_ecpU`):
`cpring (ecpU x₀) = node (ecpU x₀) :: ecpU x₀ :: map icpU (cpring x₀)`. -/
theorem cpring_ecpU :
    (G.ecpU x₀).map.cpring (G.ecpU x₀).pt =
      (G.ecpU x₀).map.node (G.ecpU x₀).pt :: (G.ecpU x₀).pt :: (G.cpring x₀).map (G.icpU x₀) := by
  set H := (G.ecpU x₀).map with hH
  have hpos := G.minimalPeriod_node_pos x₀
  have hper : minimalPeriod H.node (G.ecpU x₀).pt = minimalPeriod G.node x₀ + 2 :=
    G.minimalPeriod_ecpU x₀
  have hit : ∀ j, j < minimalPeriod G.node x₀ →
      H.node^[j + 2] (G.ecpU x₀).pt = G.icpU x₀ (G.node^[j + 2] x₀) :=
    fun j hj => G.ecpU_node_iterate x₀ j hj
  have hit0 : H.node^[minimalPeriod G.node x₀ + 2] (G.ecpU x₀).pt = (G.ecpU x₀).pt :=
    G.ecpU_node_iterate_period x₀
  apply List.ext_getElem
  · rw [H.size_cpring]
    erw [List.length_cons, List.length_cons, List.length_map, size_cpring, hper]
  intro k h1 h2
  rw [H.getElem_cpring, hper]
  rcases k with _ | _ | k
  · rw [Nat.sub_zero, iterate_succ_apply', hit0]
    rfl
  · rw [show minimalPeriod G.node x₀ + 2 + 1 - (0 + 1) = minimalPeriod G.node x₀ + 2 by omega,
      hit0]
    rfl
  · have hk : k < minimalPeriod G.node x₀ := by
      erw [List.length_cons, List.length_cons, List.length_map, size_cpring] at h2; omega
    erw [List.getElem_cons_succ, List.getElem_cons_succ, List.getElem_map, getElem_cpring]
    rw [show minimalPeriod G.node x₀ + 2 + 1 - (k + 1 + 1) =
      (minimalPeriod G.node x₀ - 1 - k) + 2 by omega, hit _ (by omega)]
    congr 2
    omega

/-- Gonthier's `size_cpring_ecpU`: the `U` step adds two darts to the ring. -/
theorem size_cpring_ecpU :
    ((G.ecpU x₀).map.cpring (G.ecpU x₀).pt).length = (G.cpring x₀).length + 2 := by
  rw [cpring_ecpU]
  erw [List.length_cons, List.length_cons, List.length_map]

/-- Gonthier's `plain_ecpU`: the `U` step keeps the map plain. -/
theorem plain_ecpU (h : G.Plain) : (G.ecpU x₀).map.Plain := by
  rintro (_ | _ | x)
  · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, nofun⟩
  · refine ⟨?_, ?_⟩
    · change icp (G.edge (G.edge x)) = icp x
      rw [(h x).1]
    · change icp (G.edge x) ≠ icp x
      exact fun e => (h x).2 (EcpDart.icp_injective e)

theorem ecpU_node_icp_of_not_cnode {y : G.Dart} (hy : ¬ G.cnode x₀ y) :
    G.ecpUNode x₀ (icp y) = icp (G.node y) :=
  G.ecpU_node_icp_of_ne x₀ fun h => hy (h ▸ G.cnode_node x₀)

/-- Gonthier's `cubic_ecpU`: the `U` step keeps quasicubicity with respect to the reversed
ring. -/
theorem cubic_ecpU (h : G.Quasicubic (G.cpring x₀).reverse) :
    (G.ecpU x₀).map.Quasicubic ((G.ecpU x₀).map.cpring (G.ecpU x₀).pt).reverse := by
  rw [cpring_ecpU]
  rintro (_ | _ | x) hx
  · exact absurd (List.mem_reverse.mpr (List.mem_cons_of_mem _ List.mem_cons_self)) hx
  · exact absurd (List.mem_reverse.mpr List.mem_cons_self) hx
  have hx' : x ∉ (G.cpring x₀).reverse := fun h' => hx (List.mem_reverse.mpr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (f := G.icpU x₀) (List.mem_reverse.mp h')))))
  obtain ⟨h3, h1⟩ := h x hx'
  have hc : ∀ y, G.cnode x y → ¬ G.cnode x₀ y := fun y hxy hy =>
    hx' (List.mem_reverse.mpr ((G.mem_cpring x₀ x).mpr (cnode_trans hy (cnode_symm hxy))))
  have hn : ∀ y, G.cnode x y → G.ecpUNode x₀ (icp y) = icp (G.node y) := fun y hy =>
    G.ecpU_node_icp_of_not_cnode x₀ (hc y hy)
  have c1 : G.cnode x (G.node x) := G.cnode_node x
  have c2 : G.cnode x (G.node (G.node x)) := cnode_trans c1 (G.cnode_node _)
  refine ⟨?_, ?_⟩
  · change G.ecpUNode x₀ (G.ecpUNode x₀ (G.ecpUNode x₀ (icp x))) = icp x
    rw [hn x (cnode_refl _ _), hn _ c1, hn _ c2, h3]
  · change G.ecpUNode x₀ (icp x) ≠ icp x
    rw [hn x (cnode_refl _ _)]
    exact fun e => h1 (EcpDart.icp_injective e)

/-- Gonthier's `connected_ecpU`: the `U` step keeps the map connected. -/
theorem connected_ecpU (hG : G.Connected) : (G.ecpU x₀).map.Connected := by
  set H := (G.ecpU x₀).map with hH
  have rel : ∀ a b : H.Dart, H.glink a b → Relation.EqvGen H.glink a b :=
    fun a b h => Relation.EqvGen.rel _ _ h
  have hN : ∀ a : H.Dart, Relation.EqvGen H.glink a (H.node a) :=
    fun a => rel _ _ (Or.inr (Or.inl rfl))
  have hF : ∀ a : H.Dart, Relation.EqvGen H.glink a (H.face a) :=
    fun a => rel _ _ (Or.inr (Or.inr rfl))
  have hE : ∀ a : H.Dart, Relation.EqvGen H.glink a (H.edge a) :=
    fun a => rel _ _ (Or.inl rfl)
  have hstep : ∀ a b, G.glink a b →
      Relation.EqvGen H.glink (G.icpU x₀ a) (G.icpU x₀ b) := by
    rintro a b (rfl | rfl | rfl)
    · exact hE _
    · by_cases ha : a = G.node x₀
      · have e2 : H.node (H.node (H.node (G.icpU x₀ a))) = G.icpU x₀ (G.node a) := by
          change G.ecpUNode x₀ (G.ecpUNode x₀ (G.ecpUNode x₀ (icp a))) = icp (G.node a)
          simp [ecpUNode, ha]
        rw [← e2]
        exact (hN _).trans _ _ _ ((hN _).trans _ _ _ (hN _))
      · have e : H.node (G.icpU x₀ a) = G.icpU x₀ (G.node a) := G.ecpU_node_icp_of_ne x₀ ha
        rw [← e]; exact hN _
    · by_cases ha : G.face a = G.node x₀
      · have e2 : H.face (H.face (G.icpU x₀ a)) = G.icpU x₀ (G.face a) := by
          change G.ecpUFace x₀ (G.ecpUFace x₀ (icp a)) = icp (G.face a)
          simp [ecpUFace, ha]
        rw [← e2]
        exact (hF _).trans _ _ _ (hF _)
      · have e : H.face (G.icpU x₀ a) = G.icpU x₀ (G.face a) := by
          change G.ecpUFace x₀ (icp a) = icp (G.face a)
          simp [ecpUFace, ha]
        rw [← e]; exact hF _
  have hicp : ∀ y, Relation.EqvGen H.glink (G.icpU x₀ x₀) (G.icpU x₀ y) := fun y =>
    eqvGen_map (r := H.glink) (r' := G.glink) (G.icpU x₀) hstep
      (G.eqvGen_glink_of_connected hG x₀ y)
  refine H.connected_of_eqvGen (G.icpU x₀ x₀) ?_
  rintro (_ | _ | y)
  · have : H.node (G.icpU x₀ (G.node x₀)) = (G.ecpU x₀).pt := by
      change G.ecpUNode x₀ (icp (G.node x₀)) = icpX
      simp [ecpUNode]
    have e : Relation.EqvGen H.glink (G.icpU x₀ x₀) (H.node (G.icpU x₀ (G.node x₀))) :=
      (hicp _).trans _ _ _ (hN _)
    rw [this] at e
    exact e
  · have : H.face (H.edge (G.ecpU x₀).pt) = G.icpU x₀ (G.node x₀) := rfl
    have e : Relation.EqvGen H.glink (G.icpU x₀ x₀) (H.edge (G.ecpU x₀).pt) :=
      (hicp _).trans _ _ _ (by rw [← this]; exact (hF _).symm)
    exact e
  · exact hicp y

/-- Gonthier's `cface_ecpU`: the face of the new reference dart of the `U` step is a single
dart. -/
theorem cface_ecpU (u : (G.ecpU x₀).map.Dart) :
    (G.ecpU x₀).map.cface (G.ecpU x₀).pt u ↔ u = (G.ecpU x₀).pt := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := cface_iff_exists_iterate.mp h
    exact iterate_fixed (f := (G.ecpU x₀).map.face) rfl k
  · rintro rfl; exact cface_refl _ _

/-- Gonthier's `cface_icpU`: the injection into the `U` map preserves and reflects `cface`. -/
theorem cface_icpU (x y : G.Dart) :
    (G.ecpU x₀).map.cface (G.icpU x₀ x) (G.icpU x₀ y) ↔ G.cface x y := by
  set H := (G.ecpU x₀).map with hH
  constructor
  · intro h
    obtain ⟨k, hk⟩ := cface_iff_exists_iterate.mp h
    change (G.ecpUFace x₀)^[k] (icp x) = icp y at hk
    have hP : ∀ k, (∃ z, (G.ecpUFace x₀)^[k] (icp x) = icp z ∧ G.cface x z) ∨
        ((G.ecpUFace x₀)^[k] (icp x) = icpXe ∧ G.cface x (G.node x₀)) := by
      intro k
      induction k with
      | zero => exact Or.inl ⟨x, rfl, cface_refl _ _⟩
      | succ k ih =>
        rw [iterate_succ_apply']
        rcases ih with ⟨z, hz, hxz⟩ | ⟨hz, hxz⟩
        · rw [hz]
          by_cases hf : G.face z = G.node x₀
          · right
            refine ⟨by simp [ecpUFace, hf], ?_⟩
            rw [← hf]; exact cface_trans hxz (G.cface_face z)
          · left
            exact ⟨G.face z, by simp [ecpUFace, hf], cface_trans hxz (G.cface_face z)⟩
        · rw [hz]
          exact Or.inl ⟨G.node x₀, rfl, hxz⟩
    rcases hP k with ⟨z, hz, hxz⟩ | ⟨hz, _⟩
    · rw [hk] at hz
      cases hz
      exact hxz
    · rw [hk] at hz; cases hz
  · intro h
    refine G.cface_of_face_step (H := H) (G.icpU x₀) (fun z => ?_) h
    by_cases hf : G.face z = G.node x₀
    · have e : H.face (H.face (G.icpU x₀ z)) = G.icpU x₀ (G.face z) := by
        change G.ecpUFace x₀ (G.ecpUFace x₀ (icp z)) = icp (G.face z)
        simp [ecpUFace, hf]
      rw [← e]
      exact cface_trans (H.cface_face _) (H.cface_face _)
    · have e : H.face (G.icpU x₀ z) = G.icpU x₀ (G.face z) := by
        change G.ecpUFace x₀ (icp z) = icp (G.face z)
        simp [ecpUFace, hf]
      rw [← e]; exact H.cface_face _

/-- The `U` step adds one face. -/
theorem numOrbits_face_ecpU :
    numOrbits (G.ecpU x₀).map.facePerm = numOrbits G.facePerm + 1 := by
  set H := (G.ecpU x₀).map with hH
  let F : Option (Quotient (Equiv.Perm.SameCycle.setoid G.facePerm)) →
      Quotient (Equiv.Perm.SameCycle.setoid H.facePerm) := fun o =>
    match o with
    | none => ⟦(G.ecpU x₀).pt⟧
    | some q => Quotient.map (G.icpU x₀)
        (fun x y hxy => (G.cface_icpU x₀ x y).mpr hxy) q
  have hbij : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro (_ | ⟨⟨a⟩⟩) (_ | ⟨⟨b⟩⟩) h
      · rfl
      · exact absurd ((G.cface_ecpU x₀ (G.icpU x₀ b)).mp (Quotient.exact h))
          nofun
      · exact absurd ((G.cface_ecpU x₀ (G.icpU x₀ a)).mp (Quotient.exact h).symm)
          nofun
      · exact congrArg some (Quotient.sound ((G.cface_icpU x₀ a b).mp (Quotient.exact h)))
    · rintro ⟨u⟩
      rcases u with _ | _ | y
      · exact ⟨none, rfl⟩
      · refine ⟨some ⟦G.node x₀⟧, Quotient.sound ?_⟩
        change H.cface (G.icpU x₀ (G.node x₀)) (H.edge (G.ecpU x₀).pt)
        exact cface_symm (H.cface_face _)
      · exact ⟨some ⟦y⟧, rfl⟩
  unfold numOrbits
  rw [← Nat.card_congr (Equiv.ofBijective F hbij), Finite.card_option]

theorem cpring_ne_nil : G.cpring x₀ ≠ [] := by
  rw [Ne, ← List.length_eq_zero_iff, size_cpring]
  exact (G.minimalPeriod_node_pos x₀).ne'

/-- The Euler formula for a plain map, quasicubic off its ring, connected (Gonthier's
`quasicubic_Euler` for the reversed ring `cpring u`): planar if and only if
$6 (1 + \#\mathrm{faces}) = \#\mathrm{darts} + 2\,\#\mathrm{ring} + 12$. -/
theorem planar_iff_cpring (H : Hypermap) (u : H.Dart) (hplain : H.Plain)
    (hcubic : H.Quasicubic (H.cpring u).reverse) (hconn : H.Connected) :
    H.Planar ↔ 6 * (1 + numOrbits H.facePerm) =
      Fintype.card H.Dart + (2 * (H.cpring u).length + 12) := by
  have hH : H.UcyclePlainQuasicubicConnected (H.cpring u).reverse :=
    { plain := hplain, quasicubic := hcubic, ucycle := H.ucycle_rev_cpring u,
      connected := hconn }
  have hne : ¬ (H.cpring u).reverse = [] := by simpa using H.cpring_ne_nil u
  rw [quasicubic_Euler hH, List.length_reverse]
  simp only [hne, ↓reduceIte]

/-- Gonthier's `planar_ecpU`: the `U` step keeps planarity. -/
theorem planar_ecpU (hp : G.Planar) (hplain : G.Plain)
    (hcubic : G.Quasicubic (G.cpring x₀).reverse) (hconn : G.Connected) :
    (G.ecpU x₀).map.Planar := by
  have e1 := (G.planar_iff_cpring x₀ hplain hcubic hconn).mp hp
  rw [planar_iff_cpring _ _ (G.plain_ecpU x₀ hplain) (G.cubic_ecpU x₀ hcubic)
    (G.connected_ecpU x₀ hconn), numOrbits_face_ecpU, size_cpring_ecpU]
  have hcard : Fintype.card (G.ecpU x₀).map.Dart = Fintype.card G.Dart + 2 :=
    card_ecpDart G.Dart
  rw [hcard]
  omega

/-- Gonthier's `bridgeless_ecpU`: the `U` step keeps the map bridgeless. -/
theorem bridgeless_ecpU (hb : G.Bridgeless) : (G.ecpU x₀).map.Bridgeless := by
  rintro (_ | _ | x) h
  · exact absurd ((G.cface_ecpU x₀ _).mp h) nofun
  · exact absurd ((G.cface_ecpU x₀ _).mp (cface_symm h))
      nofun
  · exact hb x ((G.cface_icpU x₀ x (G.edge x)).mp h)

/-! ### The `N` step -/

theorem ecpN_node_icp_of {y : G.Dart} (h1 : y ≠ x₀) (h2 : G.node (G.node y) ≠ x₀) :
    G.ecpNNode x₀ (icp y) = icp (G.node y) := by
  simp [ecpNNode, h1, h2]

theorem node_iterate_ne (i : ℕ) (h0 : 0 < i) (h : i < minimalPeriod G.node x₀) :
    G.node^[i] x₀ ≠ x₀ := fun e =>
  absurd ((iterate_eq_iterate_iff_of_lt_minimalPeriod (f := G.node) (x := x₀) (m := i) (n := 0)
    h (G.minimalPeriod_node_pos x₀)).mp e) (by omega)

theorem ecpN_node_iterate (hl : G.LongCpring x₀) (j : ℕ)
    (hj : j + 1 ≤ minimalPeriod G.node x₀ - 2) :
    (G.ecpNNode x₀)^[j + 1] icpX = icp (G.node^[j + 1] x₀) := by
  have h3 : 2 < minimalPeriod G.node x₀ := by
    rw [← size_cpring]; exact (G.size_long_cpring x₀).mp hl
  induction j with
  | zero => simp [ecpNNode, hl]
  | succ j ih =>
    rw [show j + 1 + 1 = (j + 1) + 1 by omega, iterate_succ_apply', ih (by omega),
      ecpN_node_icp_of, ← iterate_succ_apply' G.node]
    · exact G.node_iterate_ne x₀ _ (by omega) (by omega)
    · rw [← iterate_succ_apply' G.node, ← iterate_succ_apply' G.node]
      exact G.node_iterate_ne x₀ _ (by omega) (by omega)

theorem ecpN_node_iterate_period (hl : G.LongCpring x₀) :
    (G.ecpNNode x₀)^[minimalPeriod G.node x₀ - 1] icpX = icpX := by
  have h3 : 2 < minimalPeriod G.node x₀ := by
    rw [← size_cpring]; exact (G.size_long_cpring x₀).mp hl
  rw [show minimalPeriod G.node x₀ - 1 = (minimalPeriod G.node x₀ - 3 + 1) + 1 by omega,
    iterate_succ_apply', ecpN_node_iterate G x₀ hl _ (by omega)]
  have hne : G.node^[minimalPeriod G.node x₀ - 3 + 1] x₀ ≠ x₀ :=
    G.node_iterate_ne x₀ _ (by omega) (by omega)
  have hnn : G.node (G.node (G.node^[minimalPeriod G.node x₀ - 3 + 1] x₀)) = x₀ := by
    rw [← iterate_succ_apply' G.node, ← iterate_succ_apply' G.node,
      show (minimalPeriod G.node x₀ - 3 + 1).succ.succ = minimalPeriod G.node x₀ by omega,
      G.node_iterate_minimalPeriod]
  simp only [ecpNNode, hne, hnn, ↓reduceIte]

/-- In a long ring, the node orbit of the new reference dart of the `N` step has one dart less
than the ring. -/
theorem minimalPeriod_ecpN (hl : G.LongCpring x₀) :
    minimalPeriod (G.ecpNNode x₀) icpX = minimalPeriod G.node x₀ - 1 := by
  have h3 : 2 < minimalPeriod G.node x₀ := by
    rw [← size_cpring]; exact (G.size_long_cpring x₀).mp hl
  refine minimalPeriod_eq_of_iterate (by omega) (G.ecpN_node_iterate_period x₀ hl) ?_
  intro i hi hin
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [ecpN_node_iterate G x₀ hl j (by omega)]
  exact nofun

theorem minimalPeriod_ecpN_of_not_long (hl : ¬ G.LongCpring x₀) :
    minimalPeriod (G.ecpNNode x₀) icpX = 1 :=
  minimalPeriod_eq_one_iff_isFixedPt.mpr (by simp [IsFixedPt, ecpNNode, hl])

open Classical in
/-- **The ring of the `N` step** (Gonthier's `cpring_ecpN`): for a long ring,
`cpring (ecpN x₀) = icpN (node x₀) :: ecpN x₀ :: map icpN (drop 3 (cpring x₀))`, and otherwise
`cpring (ecpN x₀) = [ecpN x₀]`. -/
theorem cpring_ecpN :
    (G.ecpN x₀).map.cpring (G.ecpN x₀).pt =
      if G.LongCpring x₀ then
        G.icpN x₀ (G.node x₀) :: (G.ecpN x₀).pt :: ((G.cpring x₀).drop 3).map (G.icpN x₀)
      else [(G.ecpN x₀).pt] := by
  set H := (G.ecpN x₀).map with hH
  by_cases hl : G.LongCpring x₀
  · simp only [hl, ↓reduceIte]
    have h3 : 2 < minimalPeriod G.node x₀ := by
      rw [← size_cpring]; exact (G.size_long_cpring x₀).mp hl
    have hper : minimalPeriod H.node (G.ecpN x₀).pt = minimalPeriod G.node x₀ - 1 :=
      G.minimalPeriod_ecpN x₀ hl
    have hit : ∀ j, j + 1 ≤ minimalPeriod G.node x₀ - 2 →
        H.node^[j + 1] (G.ecpN x₀).pt = G.icpN x₀ (G.node^[j + 1] x₀) :=
      fun j hj => G.ecpN_node_iterate x₀ hl j hj
    have hit0 : H.node^[minimalPeriod G.node x₀ - 1] (G.ecpN x₀).pt = (G.ecpN x₀).pt :=
      G.ecpN_node_iterate_period x₀ hl
    apply List.ext_getElem
    · rw [H.size_cpring, hper]
      simp only [List.length_cons, List.length_map, List.length_drop, size_cpring]
      omega
    intro k h1 h2
    rw [H.getElem_cpring, hper]
    rcases k with _ | _ | k
    · rw [Nat.sub_zero, iterate_succ_apply', hit0]
      simp [H, ecpNMap, ecpNNode, hl, icpN]
    · rw [show minimalPeriod G.node x₀ - 1 + 1 - (0 + 1) = minimalPeriod G.node x₀ - 1 by omega,
        hit0]
      rfl
    · have hk : k + 3 < minimalPeriod G.node x₀ := by
        simp only [List.length_cons, List.length_map, List.length_drop, size_cpring] at h2
        omega
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_drop, getElem_cpring]
      rw [show minimalPeriod G.node x₀ - 1 + 1 - (k + 1 + 1) =
        (minimalPeriod G.node x₀ - 3 - k) + 1 by omega, hit _ (by omega)]
      congr 2
      omega
  · simp only [hl, ↓reduceIte]
    have hper : minimalPeriod H.node (G.ecpN x₀).pt = 1 := G.minimalPeriod_ecpN_of_not_long x₀ hl
    apply List.ext_getElem
    · rw [H.size_cpring, hper]; rfl
    intro k h1 h2
    have hk : k = 0 := by simp at h2; omega
    subst hk
    rw [H.getElem_cpring, hper]
    simp [H, ecpN, ecpNMap, ecpNNode, hl]

/-- Gonthier's `size_cpring_ecpN`: the `N` step shortens the ring by one, down to one dart:
`length (cpring (ecpN x₀)) = (length (cpring x₀) - 2) + 1`. -/
theorem size_cpring_ecpN :
    ((G.ecpN x₀).map.cpring (G.ecpN x₀).pt).length = (G.cpring x₀).length - 2 + 1 := by
  rw [cpring_ecpN]
  split_ifs with hl
  · have := (G.size_long_cpring x₀).mp hl
    simp only [List.length_cons, List.length_map, List.length_drop]
    omega
  · have := (G.size_long_cpring x₀).not.mp hl
    simp only [List.length_singleton]
    omega

/-- Gonthier's `plain_ecpN`: the `N` step keeps the map plain. -/
theorem plain_ecpN (h : G.Plain) : (G.ecpN x₀).map.Plain := by
  rintro (_ | _ | x)
  · exact ⟨rfl, nofun⟩
  · exact ⟨rfl, nofun⟩
  · refine ⟨?_, ?_⟩
    · change icp (G.edge (G.edge x)) = icp x
      rw [(h x).1]
    · change icp (G.edge x) ≠ icp x
      exact fun e => (h x).2 (EcpDart.icp_injective e)

/-- Gonthier's `cubic_ecpN`: for a proper ring, the `N` step keeps quasicubicity with respect to
the reversed ring. -/
theorem cubic_ecpN (hproper : G.ProperCpring x₀) (h : G.Quasicubic (G.cpring x₀).reverse) :
    (G.ecpN x₀).map.Quasicubic ((G.ecpN x₀).map.cpring (G.ecpN x₀).pt).reverse := by
  have hfx : G.face (G.edge x₀) ≠ x₀ := fun e => hproper (by
    conv_rhs => rw [← e]
    rw [G.node_face_edge])
  have hnx : G.node x₀ ≠ x₀ := fun e => hproper e.symm
  have hnfx : G.node (G.node (G.face (G.edge x₀))) ≠ x₀ := by
    rw [G.node_face_edge]; exact fun e => hproper e.symm
  intro u hu
  rw [List.mem_reverse] at hu
  rcases u with _ | _ | x
  · exfalso; apply hu; rw [cpring_ecpN]; split_ifs <;> simp
  · -- `icpXe → icp (face (edge x₀)) → icp x₀ → icpXe`
    refine ⟨?_, nofun⟩
    change G.ecpNNode x₀ (G.ecpNNode x₀ (G.ecpNNode x₀ icpXe)) = icpXe
    simp [ecpNNode, hfx, hnx, G.node_face_edge]
  · by_cases hx0 : x = x₀
    · rw [hx0]
      refine ⟨?_, ?_⟩
      · change G.ecpNNode x₀ (G.ecpNNode x₀ (G.ecpNNode x₀ (icp x₀))) = icp x₀
        simp [ecpNNode, hfx, hnx, G.node_face_edge]
      · change G.ecpNNode x₀ (icp x₀) ≠ icp x₀
        simp [ecpNNode]
    by_cases hxf : x = G.face (G.edge x₀)
    · rw [hxf]
      refine ⟨?_, ?_⟩
      · change G.ecpNNode x₀ (G.ecpNNode x₀ (G.ecpNNode x₀ (icp (G.face (G.edge x₀))))) = _
        simp [ecpNNode, hfx, hnx, G.node_face_edge]
      · change G.ecpNNode x₀ (icp (G.face (G.edge x₀))) ≠ _
        rw [G.ecpN_node_icp_of x₀ hfx hnfx, G.node_face_edge]
        exact fun e => hfx (EcpDart.icp_injective e).symm
    -- `x` is off the ring of `x₀`
    have hxr : x ∉ G.cpring x₀ := by
      intro hx
      apply hu
      rw [cpring_ecpN]
      split_ifs with hl
      · rw [G.head_long_cpring x₀ hl] at hx
        simp only [List.mem_cons] at hx
        rcases hx with hx | hx | hx | hx
        · rw [hx]; exact List.mem_cons_self
        · exact absurd hx hx0
        · exact absurd hx hxf
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))
      · exfalso
        have h2 : (G.cpring x₀).length = 2 := by
          have := (G.size_long_cpring x₀).not.mp hl
          have := (G.size_proper_cpring x₀).mp hproper
          omega
        have hfn : G.face (G.edge x₀) = G.node x₀ := not_not.mp hl
        rw [G.head_proper_cpring x₀ hproper] at hx
        simp only [List.mem_cons] at hx
        rcases hx with hx | hx | hx
        · exact hxf (hx.trans hfn.symm)
        · exact hx0 hx
        · have : ((G.cpring x₀).drop 2).length = 0 := by simp [h2]
          rw [List.length_eq_zero_iff] at this
          rw [this] at hx; simp at hx
    have hc : ∀ y, G.cnode x y → ¬ G.cnode x₀ y := fun y hxy hy =>
      hxr ((G.mem_cpring x₀ x).mpr (cnode_trans hy (cnode_symm hxy)))
    have hn : ∀ y, G.cnode x y → G.ecpNNode x₀ (icp y) = icp (G.node y) := by
      intro y hy
      refine G.ecpN_node_icp_of x₀ (fun e => hc y hy (e ▸ cnode_refl _ _)) fun e => ?_
      apply hc y hy
      rw [← e]
      exact cnode_trans (cnode_node G y) (cnode_node G _) |> cnode_symm
    obtain ⟨h3, h1⟩ := h x (fun h' => hxr (List.mem_reverse.mp h'))
    have c1 : G.cnode x (G.node x) := G.cnode_node x
    have c2 : G.cnode x (G.node (G.node x)) := cnode_trans c1 (G.cnode_node _)
    refine ⟨?_, ?_⟩
    · change G.ecpNNode x₀ (G.ecpNNode x₀ (G.ecpNNode x₀ (icp x))) = icp x
      rw [hn x (cnode_refl _ _), hn _ c1, hn _ c2, h3]
    · change G.ecpNNode x₀ (icp x) ≠ icp x
      rw [hn x (cnode_refl _ _)]
      exact fun e => h1 (EcpDart.icp_injective e)

theorem face_edge_node_eq_of_not_long (hl : ¬ G.LongCpring x₀) :
    G.face (G.edge x₀) = G.node x₀ := not_not.mp hl

/-- Gonthier's `connected_ecpN`: the `N` step keeps the map connected. -/
theorem connected_ecpN (hG : G.Connected) : (G.ecpN x₀).map.Connected := by
  set H := (G.ecpN x₀).map with hH
  have rel : ∀ a b : H.Dart, H.glink a b → Relation.EqvGen H.glink a b :=
    fun a b h => Relation.EqvGen.rel _ _ h
  let C : H.Dart → Prop := fun u => Relation.EqvGen H.glink (G.icpN x₀ x₀) u
  have via : ∀ u v : H.Dart, H.glink u v → C u → C v := fun u v h hu =>
    hu.trans _ _ _ (rel _ _ h)
  have back : ∀ u v : H.Dart, H.glink u v → C v → C u := fun u v h hv =>
    hv.trans _ _ _ (rel _ _ h).symm
  have nfe := G.node_face_edge
  have fen := G.face_edge_node
  have hC0 : C (G.icpN x₀ x₀) := Relation.EqvGen.refl _
  have hCXe : C icpXe := via _ _ (Or.inr (Or.inl (by simp [H, ecpNMap, ecpNNode]))) hC0
  have hCX : C icpX := via _ _ (Or.inl rfl) hCXe
  have hCf : C (G.icpN x₀ (G.face (G.edge x₀))) := via _ _ (Or.inr (Or.inl rfl)) hCXe
  have hCn : C (G.icpN x₀ (G.node x₀)) := by
    by_cases hl : G.LongCpring x₀
    · exact via _ _ (Or.inr (Or.inl (by simp [H, ecpNMap, ecpNNode, hl, icpN]))) hCX
    · rw [← G.face_edge_node_eq_of_not_long x₀ hl]; exact hCf
  have both : ∀ a b, C (G.icpN x₀ a) → C (G.icpN x₀ b) →
      Relation.EqvGen H.glink (G.icpN x₀ a) (G.icpN x₀ b) := fun a b ha hb =>
    ha.symm.trans _ _ _ hb
  have hstep : ∀ a b, G.glink a b →
      Relation.EqvGen H.glink (G.icpN x₀ a) (G.icpN x₀ b) := by
    rintro a b (rfl | rfl | rfl)
    · exact rel _ _ (Or.inl rfl)
    · by_cases h1 : a = x₀
      · subst h1; exact both _ _ hC0 hCn
      by_cases h2 : G.node (G.node a) = x₀
      · have hna : G.node a = G.face (G.edge x₀) := G.node_injective (by rw [h2, nfe])
        refine both _ _ (back _ _ (Or.inr (Or.inl ?_)) hCX) (by rw [hna]; exact hCf)
        simp [H, ecpNMap, ecpNNode, h1, h2]
      · exact rel _ _ (Or.inr (Or.inl (by simp [H, ecpNMap, ecpNNode, h1, h2])))
    · by_cases h1 : a = G.edge (G.face (G.edge x₀))
      · by_cases hl : G.LongCpring x₀
        · refine (rel _ _ (Or.inr (Or.inr (show H.face (G.icpN x₀ a) = icpXe by
            simp [H, ecpNMap, ecpNFace, h1])))).trans _ _ _ (rel _ _ (Or.inr (Or.inr ?_)))
          simp [H, ecpNMap, ecpNFace, icpN, h1, hl]
        · have hfa : G.face a = x₀ := by
            rw [h1, G.face_edge_node_eq_of_not_long x₀ hl, fen]
          refine both _ _ (back _ _ (Or.inr (Or.inr ?_)) hCXe) (by rw [hfa]; exact hC0)
          simp [H, ecpNMap, ecpNFace, h1]
      by_cases h2 : a = G.edge (G.node x₀)
      · have h12 : ¬ G.edge (G.node x₀) = G.edge (G.face (G.edge x₀)) := h2 ▸ h1
        have hfa : G.face a = x₀ := by rw [h2, fen]
        refine both _ _ (back _ _ (Or.inr (Or.inr ?_)) hCX) (by rw [hfa]; exact hC0)
        simp [H, ecpNMap, ecpNFace, h2, h12]
      · exact rel _ _ (Or.inr (Or.inr (by simp [H, ecpNMap, ecpNFace, icpN, h1, h2])))
  refine H.connected_of_eqvGen (G.icpN x₀ x₀) ?_
  rintro (_ | _ | y)
  · exact hCX
  · exact hCXe
  · exact eqvGen_map (r := H.glink) (r' := G.glink) (G.icpN x₀) hstep
      (G.eqvGen_glink_of_connected hG x₀ y)

/-- Gonthier's `cface_ecpN`: the new reference dart of the `N` step lies in the face of
`icpN x₀`. -/
theorem cface_ecpN : (G.ecpN x₀).map.cface (G.ecpN x₀).pt (G.icpN x₀ x₀) :=
  (G.ecpN x₀).map.cface_face _

/-- Gonthier's `cface_icpN`: the injection into the `N` map preserves and reflects `cface`. -/
theorem cface_icpN (x y : G.Dart) :
    (G.ecpN x₀).map.cface (G.icpN x₀ x) (G.icpN x₀ y) ↔ G.cface x y := by
  set H := (G.ecpN x₀).map with hH
  have fen := G.face_edge_node
  constructor
  · intro h
    obtain ⟨k, hk⟩ := cface_iff_exists_iterate.mp h
    change (G.ecpNFace x₀)^[k] (icp x) = icp y at hk
    have hP : ∀ k, (∃ z, (G.ecpNFace x₀)^[k] (icp x) = icp z ∧ G.cface x z) ∨
        ((G.ecpNFace x₀)^[k] (icp x) = icpXe ∧ G.cface x (G.edge (G.face (G.edge x₀)))) ∨
        ((G.ecpNFace x₀)^[k] (icp x) = icpX ∧ G.cface x (G.edge (G.node x₀))) := by
      intro k
      induction k with
      | zero => exact Or.inl ⟨x, rfl, cface_refl _ _⟩
      | succ k ih =>
        rw [iterate_succ_apply']
        rcases ih with ⟨z, hz, hxz⟩ | ⟨hz, hxz⟩ | ⟨hz, hxz⟩
        · rw [hz]
          by_cases h1 : z = G.edge (G.face (G.edge x₀))
          · exact Or.inr (Or.inl ⟨by simp [ecpNFace, h1], h1 ▸ hxz⟩)
          by_cases h2 : z = G.edge (G.node x₀)
          · have h12 : ¬ G.edge (G.node x₀) = G.edge (G.face (G.edge x₀)) := h2 ▸ h1
            exact Or.inr (Or.inr ⟨by simp [ecpNFace, h2, h12], h2 ▸ hxz⟩)
          · exact Or.inl ⟨G.face z, by simp [ecpNFace, h1, h2],
              cface_trans hxz (G.cface_face z)⟩
        · rw [hz]
          by_cases hl : G.LongCpring x₀
          · exact Or.inl ⟨_, by simp [ecpNFace, hl], cface_trans hxz (G.cface_face _)⟩
          · refine Or.inr (Or.inr ⟨by simp [ecpNFace, hl], ?_⟩)
            rw [← G.face_edge_node_eq_of_not_long x₀ hl]; exact hxz
        · rw [hz]
          refine Or.inl ⟨x₀, rfl, ?_⟩
          have := cface_trans hxz (G.cface_face _)
          rwa [fen] at this
    rcases hP k with ⟨z, hz, hxz⟩ | ⟨hz, _⟩ | ⟨hz, _⟩
    · rw [hk] at hz
      cases hz
      exact hxz
    · rw [hk] at hz; cases hz
    · rw [hk] at hz; cases hz
  · intro h
    refine G.cface_of_face_step (H := H) (G.icpN x₀) (fun z => ?_) h
    by_cases h1 : z = G.edge (G.face (G.edge x₀))
    · by_cases hl : G.LongCpring x₀
      · have e : H.face (H.face (G.icpN x₀ z)) = G.icpN x₀ (G.face z) := by
          change G.ecpNFace x₀ (G.ecpNFace x₀ (icp z)) = icp (G.face z)
          simp [ecpNFace, h1, hl]
        rw [← e]
        exact cface_trans (H.cface_face _) (H.cface_face _)
      · have e : H.face (H.face (H.face (G.icpN x₀ z))) = G.icpN x₀ (G.face z) := by
          change G.ecpNFace x₀ (G.ecpNFace x₀ (G.ecpNFace x₀ (icp z))) = icp (G.face z)
          rw [h1, G.face_edge_node_eq_of_not_long x₀ hl, fen]
          simp [ecpNFace, hl, G.face_edge_node_eq_of_not_long x₀ hl]
        rw [← e]
        exact cface_trans (H.cface_face _) (cface_trans (H.cface_face _) (H.cface_face _))
    by_cases h2 : z = G.edge (G.node x₀)
    · have h12 : ¬ G.edge (G.node x₀) = G.edge (G.face (G.edge x₀)) := h2 ▸ h1
      have e : H.face (H.face (G.icpN x₀ z)) = G.icpN x₀ (G.face z) := by
        change G.ecpNFace x₀ (G.ecpNFace x₀ (icp z)) = icp (G.face z)
        rw [h2, fen]
        simp [ecpNFace, h12]
      rw [← e]
      exact cface_trans (H.cface_face _) (H.cface_face _)
    · have e : H.face (G.icpN x₀ z) = G.icpN x₀ (G.face z) := by
        change G.ecpNFace x₀ (icp z) = icp (G.face z)
        simp [ecpNFace, h1, h2]
      rw [← e]; exact H.cface_face _

/-- Gonthier's `fband_icpN`: every dart of the `N` map lies in the face of an injected dart. -/
theorem fband_icpN (u : (G.ecpN x₀).map.Dart) :
    ∃ x, (G.ecpN x₀).map.cface u (G.icpN x₀ x) := by
  rcases u with _ | _ | x
  · exact ⟨x₀, G.cface_ecpN x₀⟩
  · refine ⟨G.edge (G.face (G.edge x₀)), cface_symm ?_⟩
    have e : (G.ecpN x₀).map.face (G.icpN x₀ (G.edge (G.face (G.edge x₀)))) = icpXe := by
      simp [ecpNMap, ecpNFace]
    rw [← e]
    exact (G.ecpN x₀).map.cface_face _
  · exact ⟨x, cface_refl _ _⟩

/-- The `N` step keeps the number of faces. -/
theorem numOrbits_face_ecpN :
    numOrbits (G.ecpN x₀).map.facePerm = numOrbits G.facePerm := by
  set H := (G.ecpN x₀).map with hH
  let F : Quotient (Equiv.Perm.SameCycle.setoid G.facePerm) →
      Quotient (Equiv.Perm.SameCycle.setoid H.facePerm) :=
    Quotient.map (G.icpN x₀) (fun x y hxy => (G.cface_icpN x₀ x y).mpr hxy)
  have hbij : Function.Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ h
      exact Quotient.sound ((G.cface_icpN x₀ a b).mp (Quotient.exact h))
    · rintro ⟨u⟩
      obtain ⟨x, hx⟩ := G.fband_icpN x₀ u
      exact ⟨⟦x⟧, Quotient.sound (cface_symm hx)⟩
  unfold numOrbits
  exact (Nat.card_congr (Equiv.ofBijective F hbij)).symm

/-- Gonthier's `planar_ecpN`: for a proper ring, the `N` step keeps planarity. -/
theorem planar_ecpN (hp : G.Planar) (hplain : G.Plain)
    (hcubic : G.Quasicubic (G.cpring x₀).reverse) (hconn : G.Connected)
    (hproper : G.ProperCpring x₀) : (G.ecpN x₀).map.Planar := by
  have e1 := (G.planar_iff_cpring x₀ hplain hcubic hconn).mp hp
  rw [planar_iff_cpring _ _ (G.plain_ecpN x₀ hplain) (G.cubic_ecpN x₀ hproper hcubic)
    (G.connected_ecpN x₀ hconn), numOrbits_face_ecpN, size_cpring_ecpN]
  have hcard : Fintype.card (G.ecpN x₀).map.Dart = Fintype.card G.Dart + 2 :=
    card_ecpDart G.Dart
  have h2 := (G.size_proper_cpring x₀).mp hproper
  rw [hcard]
  omega

/-! ### The `Y` step -/

/-- The ring of the `U` step is proper. -/
theorem properCpring_ecpU : (G.ecpU x₀).map.ProperCpring (G.ecpU x₀).pt := nofun

/-- The ring of the `U` step is long. -/
theorem longCpring_ecpU : (G.ecpU x₀).map.LongCpring (G.ecpU x₀).pt := nofun

theorem ecpY_eq : G.ecpY x₀ = (G.ecpU x₀).map.ecpN (G.ecpU x₀).pt := rfl

/-- Gonthier's `plain_ecpY`. -/
theorem plain_ecpY (h : G.Plain) : (G.ecpY x₀).map.Plain :=
  (G.ecpU x₀).map.plain_ecpN _ (G.plain_ecpU x₀ h)

/-- Gonthier's `cubic_ecpY`. -/
theorem cubic_ecpY (h : G.Quasicubic (G.cpring x₀).reverse) :
    (G.ecpY x₀).map.Quasicubic ((G.ecpY x₀).map.cpring (G.ecpY x₀).pt).reverse :=
  (G.ecpU x₀).map.cubic_ecpN _ (G.properCpring_ecpU x₀) (G.cubic_ecpU x₀ h)

/-- Gonthier's `size_cpring_ecpY`: the `Y` step adds one dart to the ring. -/
theorem size_cpring_ecpY :
    ((G.ecpY x₀).map.cpring (G.ecpY x₀).pt).length = (G.cpring x₀).length + 1 := by
  rw [ecpY_eq, size_cpring_ecpN, size_cpring_ecpU]
  omega

/-- Gonthier's `connected_ecpY`. -/
theorem connected_ecpY (hG : G.Connected) : (G.ecpY x₀).map.Connected :=
  (G.ecpU x₀).map.connected_ecpN _ (G.connected_ecpU x₀ hG)

/-- Gonthier's `planar_ecpY`. -/
theorem planar_ecpY (hp : G.Planar) (hplain : G.Plain)
    (hcubic : G.Quasicubic (G.cpring x₀).reverse) (hconn : G.Connected) :
    (G.ecpY x₀).map.Planar :=
  (G.ecpU x₀).map.planar_ecpN _ (G.planar_ecpU x₀ hp hplain hcubic hconn)
    (G.plain_ecpU x₀ hplain) (G.cubic_ecpU x₀ hcubic) (G.connected_ecpU x₀ hconn)
    (G.properCpring_ecpU x₀)

/-- Gonthier's `icpY_inj`. -/
theorem icpY_inj : Function.Injective (G.icpY x₀) := fun _ _ h => by
  cases h; rfl

/-- Gonthier's `icpY_edge`: `edge (icpY x) = icpY (edge x)`. -/
theorem icpY_edge (x : G.Dart) : (G.ecpY x₀).map.edge (G.icpY x₀ x) = G.icpY x₀ (G.edge x) :=
  rfl

/-- Gonthier's `icpY_node`: `node (icpY x) = icpY (node x)` for `x ∉ [node x₀, x₀]`. -/
theorem icpY_node {x : G.Dart} (h1 : x ≠ G.node x₀) (h2 : x ≠ x₀) :
    (G.ecpY x₀).map.node (G.icpY x₀ x) = G.icpY x₀ (G.node x) := by
  have h2' : G.node x ≠ G.node x₀ := fun e => h2 (G.node_injective e)
  simp [ecpY, ecpUMap, ecpNMap, ecpNNode, ecpUNode, icpY, h1, h2']

theorem node_ecpY : (G.ecpY x₀).map.node (G.ecpY x₀).pt = icp icpXe := by
  simp [ecpY, ecpUMap, ecpNMap, ecpNNode, ecpUNode, LongCpring, ecpEdge, ecpUFace]

/-- **The ring of the `Y` step** (Gonthier's `cpring_ecpY`):
`cpring (ecpY x₀) = node (ecpY x₀) :: ecpY x₀ :: map icpY (behead (cpring x₀))`. -/
theorem cpring_ecpY :
    (G.ecpY x₀).map.cpring (G.ecpY x₀).pt =
      (G.ecpY x₀).map.node (G.ecpY x₀).pt :: (G.ecpY x₀).pt ::
        (G.cpring x₀).tail.map (G.icpY x₀) := by
  classical
  have h := (G.ecpU x₀).map.cpring_ecpN (G.ecpU x₀).pt
  rw [ite_eq_left (G.longCpring_ecpU x₀), cpring_ecpU] at h
  refine h.trans ?_
  rw [node_ecpY]
  rcases hR : G.cpring x₀ with _ | ⟨a, R⟩
  · exact absurd hR (G.cpring_ne_nil x₀)
  · simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.tail_cons, List.map_map]
    rfl

/-- Gonthier's `drop2_cpring_ecpY`. -/
theorem drop2_cpring_ecpY :
    ((G.ecpY x₀).map.cpring (G.ecpY x₀).pt).drop 2 = (G.cpring x₀).tail.map (G.icpY x₀) := by
  rw [cpring_ecpY]; rfl

/-- Gonthier's `cface_icpY`: the injection into the `Y` map preserves and reflects `cface`. -/
theorem cface_icpY (x y : G.Dart) :
    (G.ecpY x₀).map.cface (G.icpY x₀ x) (G.icpY x₀ y) ↔ G.cface x y :=
  ((G.ecpU x₀).map.cface_icpN _ (G.icpU x₀ x) (G.icpU x₀ y)).trans (G.cface_icpU x₀ x y)

theorem face_ecpY_pt : (G.ecpY x₀).map.face (G.ecpY x₀).pt = icp icpX := rfl

theorem face_face_ecpY_pt :
    (G.ecpY x₀).map.face ((G.ecpY x₀).map.face (G.ecpY x₀).pt) = (G.ecpY x₀).pt := by
  simp [ecpY, ecpUMap, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUNode]

/-- Gonthier's `cface_ecpY`: the new face of the `Y` step is `[ecpY x₀, face (ecpY x₀)]`. -/
theorem cface_ecpY (u : (G.ecpY x₀).map.Dart) :
    (G.ecpY x₀).map.cface (G.ecpY x₀).pt u ↔
      u = (G.ecpY x₀).pt ∨ u = (G.ecpY x₀).map.face (G.ecpY x₀).pt := by
  have hcyc : CyclePath (fun a b => (G.ecpY x₀).map.facePerm a = b)
      [(G.ecpY x₀).pt, (G.ecpY x₀).map.face (G.ecpY x₀).pt] := by
    change List.IsChain _ [_, _, _]
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨rfl, G.face_face_ecpY_pt x₀⟩
  rw [cface, sameCycle_iff_mem_of_cyclePath hcyc List.mem_cons_self]
  simp

/-- Gonthier's `cface_node_ecpY`: `node (ecpY x₀)` lies in the face of `icpY (node x₀)`. -/
theorem cface_node_ecpY :
    (G.ecpY x₀).map.cface ((G.ecpY x₀).map.node (G.ecpY x₀).pt) (G.icpY x₀ (G.node x₀)) := by
  have e : (G.ecpY x₀).map.face ((G.ecpY x₀).map.node (G.ecpY x₀).pt) =
      G.icpY x₀ (G.node x₀) := by
    rw [node_ecpY]
    simp [ecpY, ecpUMap, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUNode, icpY]
  rw [← e]
  exact (G.ecpY x₀).map.cface_face _

/-- Gonthier's `fband_icpY`: every dart of the `Y` map lies in the face of an injected dart or in
the new face. -/
theorem fband_icpY (u : (G.ecpY x₀).map.Dart) :
    (∃ x, (G.ecpY x₀).map.cface u (G.icpY x₀ x)) ∨ (G.ecpY x₀).map.cface (G.ecpY x₀).pt u := by
  obtain ⟨v, huv⟩ := (G.ecpU x₀).map.fband_icpN _ u
  rcases v with _ | _ | x
  · right
    refine cface_symm (cface_trans huv ?_)
    exact cface_symm ((G.ecpY x₀).map.cface_face _)
  · left
    refine ⟨G.node x₀, cface_trans huv ?_⟩
    exact ((G.ecpU x₀).map.cface_icpN _ icpXe (icp (G.node x₀))).mpr
      ((G.ecpU x₀).map.cface_face _)
  · exact Or.inl ⟨x, huv⟩

/-- Gonthier's `bridgeless_ecpY`: the `Y` step keeps the map bridgeless. -/
theorem bridgeless_ecpY (hb : G.Bridgeless) : (G.ecpY x₀).map.Bridgeless := by
  have hU := G.bridgeless_ecpU x₀ hb
  rintro (_ | _ | (_ | _ | x)) h
  · rcases (G.cface_ecpY x₀ _).mp h with e | e <;> exact absurd e nofun
  · rcases (G.cface_ecpY x₀ _).mp (cface_symm h) with e | e <;> exact absurd e nofun
  · exact hU icpX (((G.ecpU x₀).map.cface_icpN _ icpX icpXe).mp h)
  · exact hU icpXe (((G.ecpU x₀).map.cface_icpN _ icpXe icpX).mp h)
  · exact hb x ((G.cface_icpY x₀ x (G.edge x)).mp h)

/-! ### The `H` step -/

/-- The ring of the `Y` step is proper. -/
theorem properCpring_ecpY : (G.ecpY x₀).map.ProperCpring (G.ecpY x₀).pt := by
  intro h
  rw [node_ecpY] at h
  exact absurd h nofun

/-- The ring of the `Y` step is long exactly when the ring of `x₀` is proper. -/
theorem longCpring_ecpY_iff :
    (G.ecpY x₀).map.LongCpring (G.ecpY x₀).pt ↔ G.ProperCpring x₀ := by
  rw [size_long_cpring, size_cpring_ecpY, size_proper_cpring]
  omega

theorem ecpH_eq : G.ecpH x₀ = (G.ecpY x₀).map.ecpN (G.ecpY x₀).pt := rfl

/-- Gonthier's `plain_ecpH`. -/
theorem plain_ecpH (h : G.Plain) : (G.ecpH x₀).map.Plain :=
  (G.ecpY x₀).map.plain_ecpN _ (G.plain_ecpY x₀ h)

/-- Gonthier's `cubic_ecpH`. -/
theorem cubic_ecpH (h : G.Quasicubic (G.cpring x₀).reverse) :
    (G.ecpH x₀).map.Quasicubic ((G.ecpH x₀).map.cpring (G.ecpH x₀).pt).reverse :=
  (G.ecpY x₀).map.cubic_ecpN _ (G.properCpring_ecpY x₀) (G.cubic_ecpY x₀ h)

/-- Gonthier's `size_cpring_ecpH`: the `H` step keeps the size of the ring. -/
theorem size_cpring_ecpH :
    ((G.ecpH x₀).map.cpring (G.ecpH x₀).pt).length = (G.cpring x₀).length := by
  rw [ecpH_eq, size_cpring_ecpN, size_cpring_ecpY]
  have := G.minimalPeriod_node_pos x₀
  rw [size_cpring]
  omega

/-- Gonthier's `connected_ecpH`. -/
theorem connected_ecpH (hG : G.Connected) : (G.ecpH x₀).map.Connected :=
  (G.ecpY x₀).map.connected_ecpN _ (G.connected_ecpY x₀ hG)

/-- Gonthier's `planar_ecpH`. -/
theorem planar_ecpH (hp : G.Planar) (hplain : G.Plain)
    (hcubic : G.Quasicubic (G.cpring x₀).reverse) (hconn : G.Connected) :
    (G.ecpH x₀).map.Planar :=
  (G.ecpY x₀).map.planar_ecpN _ (G.planar_ecpY x₀ hp hplain hcubic hconn)
    (G.plain_ecpY x₀ hplain) (G.cubic_ecpY x₀ hcubic) (G.connected_ecpY x₀ hconn)
    (G.properCpring_ecpY x₀)

/-- Gonthier's `icpH_inj`. -/
theorem icpH_inj : Function.Injective (G.icpH x₀) := fun _ _ h => by
  cases h; rfl

/-- Gonthier's `icpH_edge`: `edge (icpH x) = icpH (edge x)`. -/
theorem icpH_edge (x : G.Dart) : (G.ecpH x₀).map.edge (G.icpH x₀ x) = G.icpH x₀ (G.edge x) :=
  rfl

/-- Gonthier's `icpH_node`: `node (icpH x) = icpH (node x)` for
`x ∉ [node x₀, x₀, face (edge x₀)]`. -/
theorem icpH_node {x : G.Dart} (h1 : x ≠ G.node x₀) (h2 : x ≠ x₀)
    (h3 : x ≠ G.face (G.edge x₀)) :
    (G.ecpH x₀).map.node (G.icpH x₀ x) = G.icpH x₀ (G.node x) := by
  have h2' : G.node x ≠ G.node x₀ := fun e => h2 (G.node_injective e)
  have h3' : G.node x ≠ x₀ := fun e => h3 (G.node_injective (by rw [e, G.node_face_edge]))
  have hn : (G.ecpY x₀).map.node (G.icpY x₀ x) = G.icpY x₀ (G.node x) := G.icpY_node x₀ h1 h2
  have hnn : (G.ecpY x₀).map.node (G.icpY x₀ (G.node x)) = G.icpY x₀ (G.node (G.node x)) :=
    G.icpY_node x₀ (fun e => h2 (G.node_injective e)) h3'
  change (G.ecpY x₀).map.ecpNNode (G.ecpY x₀).pt (icp (G.icpY x₀ x)) =
    icp (G.icpY x₀ (G.node x))
  have e1 : G.icpY x₀ x ≠ (G.ecpY x₀).pt := nofun
  have e2 : (G.ecpY x₀).map.node ((G.ecpY x₀).map.node (G.icpY x₀ x)) ≠ (G.ecpY x₀).pt := by
    rw [hn, hnn]; exact nofun
  rw [(G.ecpY x₀).map.ecpN_node_icp_of _ e1 e2, hn]

theorem node_ecpH (hproper : G.ProperCpring x₀) :
    (G.ecpH x₀).map.node (G.ecpH x₀).pt = icp ((G.ecpY x₀).map.node (G.ecpY x₀).pt) := by
  have hl := (G.longCpring_ecpY_iff x₀).mpr hproper
  change (G.ecpY x₀).map.ecpNNode (G.ecpY x₀).pt icpX = _
  simp [ecpNNode, hl]

/-- **The ring of the `H` step** (Gonthier's `cpring_ecpH`): for a proper ring,
`cpring (ecpH x₀) = node (ecpH x₀) :: ecpH x₀ :: map icpH (drop 2 (cpring x₀))`. -/
theorem cpring_ecpH (hproper : G.ProperCpring x₀) :
    (G.ecpH x₀).map.cpring (G.ecpH x₀).pt =
      (G.ecpH x₀).map.node (G.ecpH x₀).pt :: (G.ecpH x₀).pt ::
        ((G.cpring x₀).drop 2).map (G.icpH x₀) := by
  classical
  have hl := (G.longCpring_ecpY_iff x₀).mpr hproper
  have h := (G.ecpY x₀).map.cpring_ecpN (G.ecpY x₀).pt
  rw [ite_eq_left hl, cpring_ecpY] at h
  refine h.trans ?_
  rw [node_ecpH G x₀ hproper]
  have h2 := (G.size_proper_cpring x₀).mp hproper
  rcases hR : G.cpring x₀ with _ | ⟨a, _ | ⟨b, R⟩⟩
  · exact absurd hR (G.cpring_ne_nil x₀)
  · rw [hR] at h2; simp at h2
  · simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.tail_cons, List.map_map]
    rfl

/-- Gonthier's `drop2_cpring_ecpH`. -/
theorem drop2_cpring_ecpH (hproper : G.ProperCpring x₀) :
    ((G.ecpH x₀).map.cpring (G.ecpH x₀).pt).drop 2 = ((G.cpring x₀).drop 2).map (G.icpH x₀) := by
  rw [cpring_ecpH G x₀ hproper]; rfl

/-- Gonthier's `cface_icpH`: the injection into the `H` map preserves and reflects `cface`. -/
theorem cface_icpH (x y : G.Dart) :
    (G.ecpH x₀).map.cface (G.icpH x₀ x) (G.icpH x₀ y) ↔ G.cface x y :=
  ((G.ecpY x₀).map.cface_icpN _ (G.icpY x₀ x) (G.icpY x₀ y)).trans (G.cface_icpY x₀ x y)

/-- Gonthier's `cface_node_ecpH`: for a proper ring, `node (ecpH x₀)` lies in the face of
`icpH (node x₀)`. -/
theorem cface_node_ecpH (hproper : G.ProperCpring x₀) :
    (G.ecpH x₀).map.cface ((G.ecpH x₀).map.node (G.ecpH x₀).pt) (G.icpH x₀ (G.node x₀)) := by
  have hp' : ¬ x₀ = G.node x₀ := hproper
  have e : (G.ecpH x₀).map.face ((G.ecpH x₀).map.node (G.ecpH x₀).pt) =
      G.icpH x₀ (G.node x₀) := by
    rw [node_ecpH G x₀ hproper, node_ecpY]
    simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUNode, ecpNNode, icpH,
      LongCpring, G.face_edge_node, hp']
  rw [← e]
  exact (G.ecpH x₀).map.cface_face _

theorem face_ecpH_pt : (G.ecpH x₀).map.face (G.ecpH x₀).pt = icp (G.ecpY x₀).pt := rfl

theorem face_face_ecpH_pt (hproper : G.ProperCpring x₀) :
    (G.ecpH x₀).map.face ((G.ecpH x₀).map.face (G.ecpH x₀).pt) = icp (icp icpX) := by
  have hp' : ¬ x₀ = G.node x₀ := hproper
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUNode, ecpNNode,
    LongCpring, G.face_edge_node, hp']

theorem face_face_face_ecpH_pt (hproper : G.ProperCpring x₀) :
    (G.ecpH x₀).map.face ((G.ecpH x₀).map.face ((G.ecpH x₀).map.face (G.ecpH x₀).pt)) =
      (G.ecpH x₀).pt := by
  rw [face_face_ecpH_pt G x₀ hproper]
  have hp' : ¬ x₀ = G.node x₀ := hproper
  simp [ecpH, ecpY, ecpUMap, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUNode, ecpNNode,
    LongCpring, G.face_edge_node, hp']

/-- Gonthier's `cface_ecpH`: for a proper ring, the new face of the `H` step is
`[ecpH x₀, face (ecpH x₀), face (face (ecpH x₀))]`. -/
theorem cface_ecpH (hproper : G.ProperCpring x₀) (u : (G.ecpH x₀).map.Dart) :
    (G.ecpH x₀).map.cface (G.ecpH x₀).pt u ↔
      u = (G.ecpH x₀).pt ∨ u = (G.ecpH x₀).map.face (G.ecpH x₀).pt ∨
        u = (G.ecpH x₀).map.face ((G.ecpH x₀).map.face (G.ecpH x₀).pt) := by
  have hcyc : CyclePath (fun a b => (G.ecpH x₀).map.facePerm a = b)
      [(G.ecpH x₀).pt, (G.ecpH x₀).map.face (G.ecpH x₀).pt,
        (G.ecpH x₀).map.face ((G.ecpH x₀).map.face (G.ecpH x₀).pt)] := by
    change List.IsChain _ [_, _, _, _]
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨rfl, rfl, G.face_face_face_ecpH_pt x₀ hproper⟩
  rw [cface, sameCycle_iff_mem_of_cyclePath hcyc List.mem_cons_self]
  simp

/-- Gonthier's `fband_icpH`: every dart of the `H` map lies in the face of an injected dart or in
the new face. -/
theorem fband_icpH (u : (G.ecpH x₀).map.Dart) :
    (∃ x, (G.ecpH x₀).map.cface u (G.icpH x₀ x)) ∨ (G.ecpH x₀).map.cface (G.ecpH x₀).pt u := by
  obtain ⟨v, huv⟩ := (G.ecpY x₀).map.fband_icpN _ u
  rcases G.fband_icpY x₀ v with ⟨x, hvx⟩ | hv
  · exact Or.inl ⟨x, cface_trans huv (((G.ecpY x₀).map.cface_icpN _ v _).mpr hvx)⟩
  · right
    refine cface_trans ((G.ecpH x₀).map.cface_face _) ?_
    exact cface_trans (((G.ecpY x₀).map.cface_icpN _ _ v).mpr hv) (cface_symm huv)

/-- Gonthier's `bridgeless_ecpH`: for a proper ring, the `H` step keeps the map bridgeless. -/
theorem bridgeless_ecpH (hb : G.Bridgeless) (hproper : G.ProperCpring x₀) :
    (G.ecpH x₀).map.Bridgeless := by
  have hY := G.bridgeless_ecpY x₀ hb
  rintro (_ | _ | y) h
  · rcases (G.cface_ecpH x₀ hproper _).mp h with e | e | e
    · exact absurd e nofun
    · rw [face_ecpH_pt] at e; exact absurd e nofun
    · rw [face_face_ecpH_pt G x₀ hproper] at e; exact absurd e nofun
  · rcases (G.cface_ecpH x₀ hproper _).mp (cface_symm h) with e | e | e
    · exact absurd e nofun
    · rw [face_ecpH_pt] at e; exact absurd e nofun
    · rw [face_face_ecpH_pt G x₀ hproper] at e; exact absurd e nofun
  · exact hY y (((G.ecpY x₀).map.cface_icpN _ y _).mp h)

/-! ### Adjacency in the step maps -/

/-- Gonthier's `adj_icpU`: the injection into the `U` map preserves and reflects `adj`. -/
theorem adj_icpU (x y : G.Dart) :
    (G.ecpU x₀).map.adj (G.icpU x₀ x) (G.icpU x₀ y) ↔ G.adj x y := by
  constructor
  · rintro ⟨z, hxz, hzy⟩
    rcases z with _ | _ | w
    · exact absurd ((G.cface_ecpU x₀ _).mp (cface_symm hxz)) nofun
    · exact absurd ((G.cface_ecpU x₀ _).mp hzy) nofun
    · exact ⟨w, (G.cface_icpU x₀ x w).mp hxz, (G.cface_icpU x₀ (G.edge w) y).mp hzy⟩
  · rintro ⟨w, hxw, hwy⟩
    exact ⟨G.icpU x₀ w, (G.cface_icpU x₀ x w).mpr hxw, (G.cface_icpU x₀ (G.edge w) y).mpr hwy⟩

/-- Gonthier's `adj_ecpU`: the faces adjacent to the new face of the `U` step are those of
`icpU (node x₀)`. -/
theorem adj_ecpU (u : (G.ecpU x₀).map.Dart) :
    (G.ecpU x₀).map.adj (G.ecpU x₀).pt u ↔ (G.ecpU x₀).map.fband [G.icpU x₀ (G.node x₀)] u := by
  have hXe : (G.ecpU x₀).map.cface ((G.ecpU x₀).map.edge (G.ecpU x₀).pt)
      (G.icpU x₀ (G.node x₀)) := (G.ecpU x₀).map.cface_face _
  simp only [fband, List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨z, hz, hzu⟩
    rw [(G.cface_ecpU x₀ z).mp hz] at hzu
    exact cface_symm (cface_trans (cface_symm hXe) hzu)
  · intro h
    exact ⟨_, cface_refl _ _, cface_trans hXe (cface_symm h)⟩

theorem cface_edge_face_edge_ecpN :
    (G.ecpN x₀).map.cface (G.icpN x₀ (G.edge (G.face (G.edge x₀))))
      ((G.ecpN x₀).map.edge (G.ecpN x₀).pt) := by
  have e : (G.ecpN x₀).map.face (G.icpN x₀ (G.edge (G.face (G.edge x₀)))) =
      (G.ecpN x₀).map.edge (G.ecpN x₀).pt := by
    simp [ecpNMap, ecpNFace, ecpEdge]
  rw [← e]
  exact (G.ecpN x₀).map.cface_face _

/-- Gonthier's `adj_icpN`: two injected darts of the `N` map are adjacent if and only if they
are adjacent in `G`, or one lies in the face of `edge (face (edge x₀))` and the other in the
face of `x₀`. -/
theorem adj_icpN (x y : G.Dart) :
    (G.ecpN x₀).map.adj (G.icpN x₀ x) (G.icpN x₀ y) ↔
      G.adj x y ∨ (G.cface (G.edge (G.face (G.edge x₀))) x ∧ G.cface x₀ y) ∨
        (G.cface (G.edge (G.face (G.edge x₀))) y ∧ G.cface x₀ x) := by
  set H := (G.ecpN x₀).map with hH
  have hX : H.cface (G.ecpN x₀).pt (G.icpN x₀ x₀) := G.cface_ecpN x₀
  have hXe := G.cface_edge_face_edge_ecpN x₀
  have ci := G.cface_icpN x₀
  constructor
  · rintro ⟨z, hxz, hzy⟩
    rcases z with _ | _ | w
    · -- `z = icpX`
      right; right
      refine ⟨(ci _ _).mp (cface_trans hXe hzy), cface_symm ((ci _ _).mp
        (cface_trans hxz hX))⟩
    · -- `z = icpXe`
      right; left
      refine ⟨cface_symm ((ci _ _).mp (cface_trans hxz (cface_symm hXe))), ?_⟩
      exact (ci _ _).mp (cface_trans (cface_symm hX) hzy)
    · exact Or.inl ⟨w, (ci x w).mp hxz, (ci (G.edge w) y).mp hzy⟩
  · rintro (⟨w, hxw, hwy⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨G.icpN x₀ w, (ci x w).mpr hxw, (ci (G.edge w) y).mpr hwy⟩
    · refine ⟨H.edge (G.ecpN x₀).pt, ?_, ?_⟩
      · exact cface_trans (cface_symm ((ci _ _).mpr h1)) hXe
      · exact cface_trans hX ((ci _ _).mpr h2)
    · refine ⟨(G.ecpN x₀).pt, ?_, ?_⟩
      · exact cface_trans (cface_symm ((ci _ _).mpr h2)) (cface_symm hX)
      · exact cface_trans (cface_symm hXe) ((ci _ _).mpr h1)

/-- Gonthier's `sub_adj_icpN`: the injection into the `N` map preserves `adj`. -/
theorem sub_adj_icpN {x y : G.Dart} (h : G.adj x y) :
    (G.ecpN x₀).map.adj (G.icpN x₀ x) (G.icpN x₀ y) :=
  (G.adj_icpN x₀ x y).mpr (Or.inl h)

/-- Gonthier's `adj_icpY`: the injection into the `Y` map preserves and reflects `adj`. -/
theorem adj_icpY (x y : G.Dart) :
    (G.ecpY x₀).map.adj (G.icpY x₀ x) (G.icpY x₀ y) ↔ G.adj x y := by
  rw [← G.adj_icpU x₀ x y]
  refine ((G.ecpU x₀).map.adj_icpN _ (G.icpU x₀ x) (G.icpU x₀ y)).trans ?_
  have hc : ∀ w, ¬ (G.ecpU x₀).map.cface (G.ecpU x₀).pt (G.icpU x₀ w) := fun w h =>
    absurd ((G.cface_ecpU x₀ _).mp h) nofun
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact absurd h (hc y)
    · exact absurd h (hc x)
  · exact Or.inl

/-- Gonthier's `adj_icpH`: the injection into the `H` map preserves and reflects `adj`. -/
theorem adj_icpH (x y : G.Dart) :
    (G.ecpH x₀).map.adj (G.icpH x₀ x) (G.icpH x₀ y) ↔ G.adj x y := by
  rw [← G.adj_icpY x₀ x y]
  refine ((G.ecpY x₀).map.adj_icpN _ (G.icpY x₀ x) (G.icpY x₀ y)).trans ?_
  have hc : ∀ w, ¬ (G.ecpY x₀).map.cface (G.ecpY x₀).pt (G.icpY x₀ w) := fun w h => by
    rcases (G.cface_ecpY x₀ _).mp h with e | e
    · exact absurd e nofun
    · rw [face_ecpY_pt] at e; exact absurd e nofun
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact absurd h (hc y)
    · exact absurd h (hc x)
  · exact Or.inl

theorem face_edge_ecpY_pt (hproper : G.ProperCpring x₀) :
    (G.ecpY x₀).map.face ((G.ecpY x₀).map.edge (G.ecpY x₀).pt) = G.icpY x₀ x₀ := by
  have hp' : ¬ x₀ = G.node x₀ := hproper
  simp [ecpY, ecpUMap, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUNode, icpY, LongCpring,
    G.face_edge_node, hp']

theorem face_edge_face_ecpY_pt :
    (G.ecpY x₀).map.face ((G.ecpY x₀).map.edge ((G.ecpY x₀).map.face (G.ecpY x₀).pt)) =
      G.icpY x₀ (G.node x₀) := by
  simp [ecpY, ecpUMap, ecpNMap, ecpNFace, ecpEdge, ecpUFace, ecpUNode, icpY]

/-- Gonthier's `adj_ecpY`: for a proper ring, the faces adjacent to the new face of the `Y` step
are those of `icpY (node x₀)` and `icpY x₀`. -/
theorem adj_ecpY (hproper : G.ProperCpring x₀) (u : (G.ecpY x₀).map.Dart) :
    (G.ecpY x₀).map.adj (G.ecpY x₀).pt u ↔
      (G.ecpY x₀).map.fband [G.icpY x₀ (G.node x₀), G.icpY x₀ x₀] u := by
  set H := (G.ecpY x₀).map with hH
  have h1 : H.cface (H.edge (G.ecpY x₀).pt) (G.icpY x₀ x₀) := by
    rw [← G.face_edge_ecpY_pt x₀ hproper]; exact H.cface_face _
  have h2 : H.cface (H.edge (H.face (G.ecpY x₀).pt)) (G.icpY x₀ (G.node x₀)) := by
    rw [← G.face_edge_face_ecpY_pt x₀]; exact H.cface_face _
  simp only [fband, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · rintro ⟨z, hz, hzu⟩
    rcases (G.cface_ecpY x₀ z).mp hz with rfl | rfl
    · exact Or.inr (cface_symm (cface_trans (cface_symm h1) hzu))
    · exact Or.inl (cface_symm (cface_trans (cface_symm h2) hzu))
  · rintro (h | h)
    · exact ⟨_, H.cface_face _, cface_trans h2 (cface_symm h)⟩
    · exact ⟨_, cface_refl _ _, cface_trans h1 (cface_symm h)⟩

/-- Gonthier's `adj_ecpH`: for a proper ring, the faces adjacent to the new face of the `H` step
are those of `icpH (node x₀)`, `icpH x₀` and `icpH (face (edge x₀))`. -/
theorem adj_ecpH (hproper : G.ProperCpring x₀) (u : (G.ecpH x₀).map.Dart) :
    (G.ecpH x₀).map.adj (G.ecpH x₀).pt u ↔
      (G.ecpH x₀).map.fband
        [G.icpH x₀ (G.node x₀), G.icpH x₀ x₀, G.icpH x₀ (G.face (G.edge x₀))] u := by
  obtain ⟨v, huv⟩ := (G.ecpY x₀).map.fband_icpN _ u
  have hface : (G.ecpH x₀).map.cface (G.ecpH x₀).pt
      ((G.ecpY x₀).map.icpN (G.ecpY x₀).pt (G.ecpY x₀).pt) :=
    (G.ecpH x₀).map.cface_face _
  rw [adj_of_cface_left hface, adj_of_cface_right huv,
    (G.ecpY x₀).map.adj_icpN _ (G.ecpY x₀).pt v, G.adj_ecpY x₀ hproper,
    G.face_edge_ecpY_pt x₀ hproper]
  have hmid : ¬ (G.ecpY x₀).map.cface ((G.ecpY x₀).map.edge (G.icpY x₀ x₀)) (G.ecpY x₀).pt :=
      fun h => by
    rcases (G.cface_ecpY x₀ _).mp (cface_symm h) with e | e
    · exact absurd e nofun
    · rw [face_ecpY_pt] at e; exact absurd e nofun
  have hfe : (G.ecpY x₀).map.cface ((G.ecpY x₀).map.edge (G.icpY x₀ x₀))
      (G.icpY x₀ (G.face (G.edge x₀))) :=
    (G.cface_icpY x₀ _ _).mpr (G.cface_face _)
  have hband : ∀ w, (G.ecpH x₀).map.cface u (G.icpH x₀ w) ↔
      (G.ecpY x₀).map.cface v (G.icpY x₀ w) := fun w =>
    ⟨fun h => ((G.ecpY x₀).map.cface_icpN _ v _).mp (cface_trans (cface_symm huv) h),
      fun h => cface_trans huv (((G.ecpY x₀).map.cface_icpN _ v _).mpr h)⟩
  simp only [fband, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, hband]
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact absurd h hmid
    · exact Or.inr (Or.inr (cface_symm (cface_trans (cface_symm hfe) h)))
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr ⟨cface_trans hfe (cface_symm h), cface_refl _ _⟩)

/-! ### Face-simple rings and kernels -/

theorem simple_of_perm {p q : List G.Dart} (h : p.Perm q) : G.Simple p ↔ G.Simple q :=
  h.pairwise_iff fun h' h'' => h' (cface_symm h'')

theorem simple_cons_of_cface {a b : G.Dart} (h : G.cface a b) (l : List G.Dart) :
    G.Simple (a :: l) ↔ G.Simple (b :: l) := by
  rw [simple_cons, simple_cons]
  have : G.fband l a ↔ G.fband l b :=
    ⟨fun ⟨y, hy, hay⟩ => ⟨y, hy, cface_trans (cface_symm h) hay⟩,
      fun ⟨y, hy, hby⟩ => ⟨y, hy, cface_trans h hby⟩⟩
  rw [this]

theorem rot_perm {α : Type*} (n : ℕ) (l : List α) : (rot n l).Perm l := by
  rw [rot]
  exact List.perm_append_comm.trans (by rw [List.take_append_drop])

/-- The `Y` step keeps a ring followed by a kernel face-simple. -/
theorem simple_ecpY_step (K : List G.Dart) (h : G.Simple (G.cpring x₀ ++ K)) :
    (G.ecpY x₀).map.Simple ((G.ecpY x₀).map.cpring (G.ecpY x₀).pt ++ K.map (G.icpY x₀)) := by
  set H := (G.ecpY x₀).map with hH
  rw [cpring_ecpY, List.cons_append, List.cons_append,
    simple_of_perm _ (List.Perm.swap _ _ _), simple_cons]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hcy⟩
    rcases (G.cface_ecpY x₀ y).mp hcy with rfl | rfl
    · rw [node_ecpY] at hy
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hy
      rcases hy with e | ⟨w, -, e⟩ | ⟨w, -, e⟩ <;> exact absurd e nofun
    · rw [node_ecpY, face_ecpY_pt] at hy
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hy
      rcases hy with e | ⟨w, -, e⟩ | ⟨w, -, e⟩ <;> exact absurd e nofun
  · rw [simple_cons_of_cface _ (G.cface_node_ecpY x₀), ← List.map_append, ← List.map_cons,
      simple_map _ (G.cface_icpY x₀), ← List.cons_append, ← G.head_cpring x₀]
    exact h

/-- The `H` step keeps a ring followed by a kernel face-simple. -/
theorem simple_ecpH_step (hproper : G.ProperCpring x₀) (K : List G.Dart)
    (h : G.Simple (G.cpring x₀ ++ K)) :
    (G.ecpH x₀).map.Simple
      ((G.ecpH x₀).map.cpring (G.ecpH x₀).pt ++ (x₀ :: K).map (G.icpH x₀)) := by
  rw [cpring_ecpH G x₀ hproper, List.cons_append, List.cons_append,
    simple_of_perm _ (List.Perm.swap _ _ _), simple_cons]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hcy⟩
    rcases (G.cface_ecpH x₀ hproper y).mp hcy with rfl | rfl | rfl
    · rw [node_ecpH G x₀ hproper, node_ecpY] at hy
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hy
      rcases hy with e | ⟨w, -, e⟩ | ⟨w, -, e⟩ <;> exact absurd e nofun
    · rw [node_ecpH G x₀ hproper, node_ecpY, face_ecpH_pt] at hy
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hy
      rcases hy with e | ⟨w, -, e⟩ | ⟨w, -, e⟩ <;> exact absurd e nofun
    · rw [node_ecpH G x₀ hproper, node_ecpY, face_face_ecpH_pt G x₀ hproper] at hy
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hy
      rcases hy with e | ⟨w, -, e⟩ | ⟨w, -, e⟩ <;> exact absurd e nofun
  · rw [simple_cons_of_cface _ (G.cface_node_ecpH x₀ hproper), ← List.map_append,
      ← List.map_cons, simple_map _ (G.cface_icpH x₀)]
    have hp : (G.node x₀ :: ((G.cpring x₀).drop 2 ++ x₀ :: K)).Perm (G.cpring x₀ ++ K) := by
      conv_rhs => rw [G.head_proper_cpring x₀ hproper]
      exact List.Perm.cons _ List.perm_middle
    rw [simple_of_perm _ hp]
    exact h

/-- The `Y` step keeps a ring followed by a kernel covering. -/
theorem cover_ecpY_step (K : List G.Dart) (h : ∀ x, G.fband (G.cpring x₀ ++ K) x)
    (u : (G.ecpY x₀).map.Dart) :
    (G.ecpY x₀).map.fband ((G.ecpY x₀).map.cpring (G.ecpY x₀).pt ++ K.map (G.icpY x₀)) u := by
  rw [cpring_ecpY]
  rcases G.fband_icpY x₀ u with ⟨x, hux⟩ | hu
  · obtain ⟨w, hw, hxw⟩ := h x
    have huw : (G.ecpY x₀).map.cface u (G.icpY x₀ w) :=
      cface_trans hux ((G.cface_icpY x₀ x w).mpr hxw)
    rw [G.head_cpring x₀, List.cons_append, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨_, List.mem_cons_self, cface_trans huw (cface_symm (G.cface_node_ecpY x₀))⟩
    · refine ⟨G.icpY x₀ w, ?_, huw⟩
      rw [List.cons_append, List.cons_append, List.mem_cons, List.mem_cons, ← List.map_append]
      exact Or.inr (Or.inr (List.mem_map_of_mem hw))
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, cface_symm hu⟩

/-- The `H` step keeps a ring followed by a kernel covering. -/
theorem cover_ecpH_step (hproper : G.ProperCpring x₀) (K : List G.Dart)
    (h : ∀ x, G.fband (G.cpring x₀ ++ K) x) (u : (G.ecpH x₀).map.Dart) :
    (G.ecpH x₀).map.fband
      ((G.ecpH x₀).map.cpring (G.ecpH x₀).pt ++ (x₀ :: K).map (G.icpH x₀)) u := by
  rw [cpring_ecpH G x₀ hproper]
  rcases G.fband_icpH x₀ u with ⟨x, hux⟩ | hu
  · obtain ⟨w, hw, hxw⟩ := h x
    have huw : (G.ecpH x₀).map.cface u (G.icpH x₀ w) :=
      cface_trans hux ((G.cface_icpH x₀ x w).mpr hxw)
    rw [G.head_proper_cpring x₀ hproper] at hw
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with e | e | hw | hw
    · rw [e] at huw
      exact ⟨_, List.mem_cons_self, cface_trans huw (cface_symm (G.cface_node_ecpH x₀ hproper))⟩
    · rw [e] at huw
      exact ⟨G.icpH x₀ x₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem List.mem_cons_self))), huw⟩
    · exact ⟨G.icpH x₀ w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map_of_mem hw))), huw⟩
    · exact ⟨G.icpH x₀ w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hw)))), huw⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, cface_symm hu⟩

/-! ### More on the `U` and `N` steps, and the `K` step -/

/-- Gonthier's `icpU_node`: `node (icpU x) = icpU (node x)` for `x ≠ node x₀`. -/
theorem icpU_node {x : G.Dart} (h : x ≠ G.node x₀) :
    (G.ecpU x₀).map.node (G.icpU x₀ x) = G.icpU x₀ (G.node x) :=
  G.ecpU_node_icp_of_ne x₀ h

/-- Gonthier's `icpU_edge`. -/
theorem icpU_edge (x : G.Dart) : (G.ecpU x₀).map.edge (G.icpU x₀ x) = G.icpU x₀ (G.edge x) :=
  rfl

/-- Gonthier's `icpU_inj`. -/
theorem icpU_inj : Function.Injective (G.icpU x₀) := EcpDart.icp_injective

/-- Gonthier's `icpN_edge`. -/
theorem icpN_edge (x : G.Dart) : (G.ecpN x₀).map.edge (G.icpN x₀ x) = G.icpN x₀ (G.edge x) :=
  rfl

/-- Gonthier's `icpN_inj`. -/
theorem icpN_inj : Function.Injective (G.icpN x₀) := EcpDart.icp_injective

/-- Gonthier's `fband_icpU`: every dart of the `U` map lies in the face of an injected dart or in
the new face. -/
theorem fband_icpU (u : (G.ecpU x₀).map.Dart) :
    (∃ x, (G.ecpU x₀).map.cface u (G.icpU x₀ x)) ∨ (G.ecpU x₀).map.cface (G.ecpU x₀).pt u := by
  rcases u with _ | _ | x
  · exact Or.inr (cface_refl _ _)
  · exact Or.inl ⟨G.node x₀, (G.ecpU x₀).map.cface_face _⟩
  · exact Or.inl ⟨x, cface_refl _ _⟩

/-- Gonthier's `rot1_cpring_ecpN`:
`rot 1 (cpring (ecpN x₀)) = ecpN x₀ :: map icpN (drop 2 (rot 1 (cpring x₀)))`. -/
theorem rot1_cpring_ecpN :
    rot 1 ((G.ecpN x₀).map.cpring (G.ecpN x₀).pt) =
      (G.ecpN x₀).pt :: ((rot 1 (G.cpring x₀)).drop 2).map (G.icpN x₀) := by
  classical
  have h := G.cpring_ecpN x₀
  by_cases hl : G.LongCpring x₀
  · rw [ite_eq_left hl] at h
    rw [h, G.head_long_cpring x₀ hl]
    simp [rot]
  · rw [ite_eq_right hl] at h
    rw [h]
    have h2 := (G.size_long_cpring x₀).not.mp hl
    have hlen : (rot 1 (G.cpring x₀)).length ≤ 2 := by rw [length_rot]; omega
    rw [List.drop_of_length_le hlen]
    rfl

theorem ecpR'_eq : (G.ecpR' x₀).pt = G.node x₀ := by
  change G.node^[minimalPeriod G.node x₀ - (minimalPeriod G.node x₀ - 1)] x₀ = _
  rw [show minimalPeriod G.node x₀ - (minimalPeriod G.node x₀ - 1) = 1 by
    have := G.minimalPeriod_node_pos x₀; omega]
  rfl

theorem ecpK_eq : G.ecpK x₀ = ((G.ecpN (G.node x₀)).map.ecpR (G.ecpN (G.node x₀)).pt 1) := by
  change ((G.ecpN (G.ecpR' x₀).pt).map.ecpR (G.ecpN (G.ecpR' x₀).pt).pt 1) = _
  rw [ecpR'_eq]

/-- Gonthier's `icpK_inj`. -/
theorem icpK_inj : Function.Injective (G.icpK x₀) := EcpDart.icp_injective

/-- Gonthier's `icpK_edge`. -/
theorem icpK_edge (x : G.Dart) : (G.ecpK x₀).map.edge (G.icpK x₀ x) = G.icpK x₀ (G.edge x) :=
  rfl

/-- Gonthier's `size_cpring_ecpK`: the `K` step shortens the ring by one, down to one dart. -/
theorem size_cpring_ecpK :
    ((G.ecpK x₀).map.cpring (G.ecpK x₀).pt).length = (G.cpring x₀).length - 2 + 1 := by
  rw [ecpK_eq, size_cpring_ecpR, size_cpring_ecpN, size_cpring, size_cpring,
    show G.node x₀ = G.node^[1] x₀ from rfl, G.minimalPeriod_node_iterate x₀ 1]

theorem rot_one_rot_pred {α : Type*} (l : List α) (hl : l ≠ []) :
    rot 1 (rot (l.length - 1) l) = l := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
  rw [rot_eq_rotate (n := l.length - 1) (l := l) (by omega),
    rot_eq_rotate (by rw [List.length_rotate]; omega),
    List.rotate_rotate, show l.length - 1 + 1 = l.length by omega, List.rotate_length]

/-- **The ring of the `K` step** (Gonthier's `cpring_ecpK`):
`cpring (ecpK x₀) = node (ecpK x₀) :: map icpK (drop 2 (cpring x₀))`. -/
theorem cpring_ecpK :
    (G.ecpK x₀).map.cpring (G.ecpK x₀).pt =
      (G.ecpK x₀).map.node (G.ecpK x₀).pt :: ((G.cpring x₀).drop 2).map (G.icpK x₀) := by
  set p := G.ecpR' x₀ with hp
  set q := p.map.ecpN p.pt with hq
  have h1 : (G.ecpK x₀).map.cpring (G.ecpK x₀).pt = rot 1 (q.map.cpring q.pt) :=
    q.map.cpring_ecpR q.pt 1
  have h2 := p.map.rot1_cpring_ecpN p.pt
  have h3 : p.map.cpring p.pt = rot (minimalPeriod G.node x₀ - 1) (G.cpring x₀) :=
    G.cpring_ecpR x₀ _
  have hnode : (G.ecpK x₀).map.node (G.ecpK x₀).pt = q.pt := by
    have e : (G.ecpK x₀).pt = q.map.face (q.map.edge q.pt) := q.map.ecpR1_eq q.pt
    change q.map.node (G.ecpK x₀).pt = _
    rw [e, q.map.node_face_edge]
  rw [h1, h2, hnode]
  change q.pt :: ((rot 1 (G.cpring p.pt)).drop 2).map (G.icpN p.pt) = _
  rw [show G.cpring p.pt = p.map.cpring p.pt from rfl, h3, ← size_cpring,
    rot_one_rot_pred _ (G.cpring_ne_nil x₀)]

/-- Gonthier's `cface_icpK`: the injection into the `K` map preserves and reflects `cface`. -/
theorem cface_icpK (x y : G.Dart) :
    (G.ecpK x₀).map.cface (G.icpK x₀ x) (G.icpK x₀ y) ↔ G.cface x y :=
  (G.ecpR' x₀).map.cface_icpN _ x y

/-- Gonthier's `adj_icpK`: two injected darts of the `K` map are adjacent if and only if they
are adjacent in `G`, or one lies in the face of `edge x₀` and the other in the face of
`node x₀`. -/
theorem adj_icpK (x y : G.Dart) :
    (G.ecpK x₀).map.adj (G.icpK x₀ x) (G.icpK x₀ y) ↔
      G.adj x y ∨ (G.cface (G.edge x₀) x ∧ G.cface (G.node x₀) y) ∨
        (G.cface (G.edge x₀) y ∧ G.cface (G.node x₀) x) := by
  refine ((G.ecpR' x₀).map.adj_icpN (G.ecpR' x₀).pt x y).trans ?_
  change G.adj x y ∨ (G.cface (G.edge (G.face (G.edge (G.ecpR' x₀).pt))) x ∧
      G.cface (G.ecpR' x₀).pt y) ∨ (G.cface (G.edge (G.face (G.edge (G.ecpR' x₀).pt))) y ∧
      G.cface (G.ecpR' x₀).pt x) ↔ _
  rw [ecpR'_eq, G.face_edge_node]

/-- Gonthier's `sub_adj_icpK`: the injection into the `K` map preserves `adj`. -/
theorem sub_adj_icpK {x y : G.Dart} (h : G.adj x y) :
    (G.ecpK x₀).map.adj (G.icpK x₀ x) (G.icpK x₀ y) :=
  (G.adj_icpK x₀ x y).mpr (Or.inl h)

/-- Gonthier's `fband_icpK`: every dart of the `K` map lies in the face of an injected dart. -/
theorem fband_icpK (u : (G.ecpK x₀).map.Dart) : ∃ x, (G.ecpK x₀).map.cface u (G.icpK x₀ x) :=
  (G.ecpR' x₀).map.fband_icpN _ u

/-- Gonthier's `cface_node_ecpK`: `node (ecpK x₀)` lies in the face of `icpK (node x₀)`. -/
theorem cface_node_ecpK :
    (G.ecpK x₀).map.cface ((G.ecpK x₀).map.node (G.ecpK x₀).pt) (G.icpK x₀ (G.node x₀)) := by
  set p := G.ecpR' x₀ with hp
  set q := p.map.ecpN p.pt with hq
  have hnode : (G.ecpK x₀).map.node (G.ecpK x₀).pt = q.pt := by
    have e : (G.ecpK x₀).pt = q.map.face (q.map.edge q.pt) := q.map.ecpR1_eq q.pt
    change q.map.node (G.ecpK x₀).pt = _
    rw [e, q.map.node_face_edge]
  rw [hnode]
  have h := p.map.cface_ecpN p.pt
  rwa [show p.map.icpN p.pt p.pt = icp (G.node x₀) from congrArg icp (G.ecpR'_eq x₀)] at h

/-- Gonthier's `cface_ecpK`: `ecpK x₀` lies in the face of `icpK (face (edge x₀))`. -/
theorem cface_ecpK :
    (G.ecpK x₀).map.cface (G.ecpK x₀).pt (G.icpK x₀ (G.face (G.edge x₀))) := by
  classical
  set p := G.ecpR' x₀ with hp
  set q := p.map.ecpN p.pt with hq
  have e : (G.ecpK x₀).pt = q.map.face (q.map.edge q.pt) := q.map.ecpR1_eq q.pt
  have hp' : p.pt = G.node x₀ := G.ecpR'_eq x₀
  change q.map.cface (G.ecpK x₀).pt (icp (G.face (G.edge x₀)))
  rw [e]
  by_cases hl : p.map.LongCpring p.pt
  · have : q.map.face (q.map.edge q.pt) = icp (G.face (G.edge x₀)) := by
      change p.map.ecpNFace p.pt icpXe = _
      simp only [ecpNFace, hl, ↓reduceIte]
      change icp (G.face (G.edge (G.face (G.edge p.pt)))) = _
      rw [hp', G.face_edge_node]
    rw [this]; exact cface_refl _ _
  · have hf : G.face (G.edge x₀) = G.node x₀ := by
      have h1 : G.face (G.edge (G.node x₀)) = G.node (G.node x₀) := by
        rw [← hp']; exact not_not.mp hl
      rw [G.face_edge_node] at h1
      apply G.node_injective
      rw [G.node_face_edge, ← h1]
    have : q.map.face (q.map.edge q.pt) = q.pt := by
      change p.map.ecpNFace p.pt icpXe = _
      simp only [ecpNFace, hl, ↓reduceIte]
      rfl
    rw [this, hf]
    have h := p.map.cface_ecpN p.pt
    rwa [show p.map.icpN p.pt p.pt = icp (G.node x₀) from congrArg icp hp'] at h

/-! ### The merge step `A` -/

theorem ecpA_face_of_cface (hc : G.cface (G.edge x₀) (G.node x₀)) (x : G.Dart) :
    (G.ecpAMap x₀).face x = G.face x := by
  simp [ecpAMap, ecpAFace, hc]

/-- Without a merge, the face permutation of the merge map is that of `G` followed by the
exchange of `face (edge x₀)` and `node x₀`. -/
theorem ecpA_facePerm_of_not_cface (hc : ¬ G.cface (G.edge x₀) (G.node x₀)) :
    (G.ecpAMap x₀).facePerm = Equiv.swap (G.face (G.edge x₀)) (G.node x₀) * G.facePerm := by
  ext z
  change (G.ecpAMap x₀).face z = Equiv.swap (G.face (G.edge x₀)) (G.node x₀) (G.face z)
  by_cases h1 : z = G.edge x₀
  · subst h1
    simp [ecpAMap, ecpAFace, hc]
  by_cases h2 : G.face z = G.node x₀
  · rw [h2, Equiv.swap_apply_right]
    simp [ecpAMap, ecpAFace, hc, h1, h2]
  · have h1' : G.face z ≠ G.face (G.edge x₀) := fun e => h1 (G.face_injective e)
    rw [Equiv.swap_apply_of_ne_of_ne h1' h2]
    simp [ecpAMap, ecpAFace, hc, h1, h2]

/-- Gonthier's `cface_icpA`: the merge map has the faces of `G`, except that the faces of
`face (edge x₀)` and `node x₀` are merged:
`cface_A x y ↔ cface x y ∨ (fband p x ∧ fband p y)` with `p = [face (edge x₀), node x₀]`. -/
theorem cface_icpA (x y : G.Dart) :
    (G.ecpAMap x₀).cface x y ↔ G.cface x y ∨
      (G.fband [G.face (G.edge x₀), G.node x₀] x ∧ G.fband [G.face (G.edge x₀), G.node x₀] y) := by
  have hb : ∀ z, G.fband [G.face (G.edge x₀), G.node x₀] z ↔
      G.cface z (G.face (G.edge x₀)) ∨ G.cface z (G.node x₀) := fun z => by
    simp [fband]
  simp only [hb]
  by_cases hc : G.cface (G.edge x₀) (G.node x₀)
  · have hF : (G.ecpAMap x₀).facePerm = G.facePerm := by
      ext z; exact G.ecpA_face_of_cface x₀ hc z
    change (G.ecpAMap x₀).facePerm.SameCycle x y ↔ _
    rw [hF]
    change G.cface x y ↔ _
    have hfn : G.cface (G.face (G.edge x₀)) (G.node x₀) :=
      cface_trans (cface_symm (G.cface_face _)) hc
    constructor
    · exact Or.inl
    · rintro (h | ⟨hx, hy⟩)
      · exact h
      · rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact cface_trans hx (cface_symm hy)
        · exact cface_trans hx (cface_trans hfn (cface_symm hy))
        · exact cface_trans hx (cface_trans (cface_symm hfn) (cface_symm hy))
        · exact cface_trans hx (cface_symm hy)
  · have hab : ¬ G.facePerm.SameCycle (G.face (G.edge x₀)) (G.node x₀) := fun h =>
      hc (cface_trans (G.cface_face _) h)
    change (G.ecpAMap x₀).facePerm.SameCycle x y ↔ _
    rw [G.ecpA_facePerm_of_not_cface x₀ hc, sameCycle_swap_mul_iff hab]
    rfl

/-- Gonthier's `sub_cface_icpA`: the merge map has coarser faces than `G`. -/
theorem sub_cface_icpA {x y : G.Dart} (h : G.cface x y) : (G.ecpAMap x₀).cface x y :=
  (G.cface_icpA x₀ x y).mpr (Or.inl h)

/-- The faces of `node x₀` and `face (edge x₀)` are merged in the merge map. -/
theorem cface_ecpA_merge : (G.ecpAMap x₀).cface (G.node x₀) (G.face (G.edge x₀)) :=
  (G.cface_icpA x₀ _ _).mpr (Or.inr ⟨⟨G.node x₀, by simp, cface_refl _ _⟩,
    ⟨G.face (G.edge x₀), by simp, cface_refl _ _⟩⟩)

/-- Gonthier's `sub_adj_icpA`: the merge map keeps the adjacencies of `G`. -/
theorem sub_adj_icpA {x y : G.Dart} (h : G.adj x y) : (G.ecpAMap x₀).adj x y := by
  obtain ⟨z, hxz, hzy⟩ := h
  refine ⟨z, G.sub_cface_icpA x₀ hxz, ?_⟩
  change (G.ecpAMap x₀).cface ((G.ecpAMap x₀).edge z) y
  have hy : (G.ecpAMap x₀).cface (G.edge z) y := G.sub_cface_icpA x₀ hzy
  have hen : ∀ w, G.cface (G.edge (G.node w)) w := fun w => by
    have := G.cface_face (G.edge (G.node w))
    rwa [G.face_edge_node] at this
  by_cases hc : G.cface (G.edge x₀) (G.node x₀)
  · by_cases h1 : z = x₀
    · have e : (G.ecpAMap x₀).edge z = G.edge (G.node (G.node x₀)) := by
        rw [h1]; simp [ecpAMap, ecpAEdge, hc]
      rw [e]
      refine cface_trans (G.sub_cface_icpA x₀ ?_) hy
      rw [h1]
      exact cface_trans (hen _) (cface_symm hc)
    by_cases h2 : z = G.node (G.node x₀)
    · have h1' : ¬ G.node (G.node x₀) = x₀ := h2 ▸ h1
      have e : (G.ecpAMap x₀).edge z = G.edge x₀ := by
        rw [h2]; simp [ecpAMap, ecpAEdge, hc, h1']
      rw [e]
      refine cface_trans (G.sub_cface_icpA x₀ ?_) hy
      rw [h2]
      exact cface_trans hc (cface_symm (hen _))
    · have e : (G.ecpAMap x₀).edge z = G.edge z := by simp [ecpAMap, ecpAEdge, hc, h1, h2]
      rw [e]; exact hy
  · have e : (G.ecpAMap x₀).edge z = G.edge z := by simp [ecpAMap, ecpAEdge, hc]
    rw [e]; exact hy

theorem node_ecpA_pt : (G.ecpA x₀).map.node (G.ecpA x₀).pt = G.face (G.edge x₀) :=
  (G.ecpAMap x₀).node_face_edge _

/-- Gonthier's `ecpA_merge`: `node (ecpA x₀)` lies in the face of `node x₀`. -/
theorem ecpA_merge : (G.ecpA x₀).map.cface ((G.ecpA x₀).map.node (G.ecpA x₀).pt) (G.node x₀) := by
  rw [node_ecpA_pt]
  exact cface_symm (G.cface_ecpA_merge x₀)

theorem ecpA_node_of {z : G.Dart} (h1 : z ≠ G.node x₀) (h2 : G.node z ≠ x₀) :
    (G.ecpAMap x₀).node z = G.node z := by
  simp [ecpAMap, ecpANode, h1, h2]

theorem ecpA_node_iterate (j : ℕ) (hj : j + 3 ≤ minimalPeriod G.node x₀) :
    (G.ecpAMap x₀).node^[j] (G.node (G.node x₀)) = G.node^[j + 2] x₀ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', ih (by omega), G.ecpA_node_of x₀, ← iterate_succ_apply' G.node]
    · intro e
      rw [show j + 2 = (j + 1) + 1 from rfl, iterate_succ_apply'] at e
      have h' : G.node^[j + 1] x₀ = x₀ := G.node_injective e
      exact G.node_iterate_ne x₀ (j + 1) (by omega) (by omega) h'
    · rw [← iterate_succ_apply' G.node]
      exact G.node_iterate_ne x₀ _ (by omega) (by omega)

open Classical in
/-- **The ring of the merge step** (Gonthier's `cpring_ecpA`): for a long ring,
`cpring (ecpA x₀) = behead (behead (cpring x₀))`, and otherwise `cpring (ecpA x₀) = cpring x₀`. -/
theorem cpring_ecpA :
    (G.ecpA x₀).map.cpring (G.ecpA x₀).pt =
      if G.LongCpring x₀ then (G.cpring x₀).tail.tail else G.cpring x₀ := by
  classical
  have hpt := G.node_ecpA_pt x₀
  by_cases hl : G.LongCpring x₀
  · rw [ite_eq_left hl]
    have h3 : 2 < minimalPeriod G.node x₀ := by
      rw [← size_cpring]; exact (G.size_long_cpring x₀).mp hl
    have hnn : (G.ecpA x₀).map.node ((G.ecpA x₀).map.node (G.ecpA x₀).pt) =
        G.node (G.node x₀) := by
      rw [hpt]
      have h1 : G.face (G.edge x₀) ≠ G.node x₀ := hl
      simp [ecpA, ecpAMap, ecpANode, h1, G.node_face_edge]
    have hper : minimalPeriod (G.ecpAMap x₀).node (G.node (G.node x₀)) =
        minimalPeriod G.node x₀ - 2 := by
      refine minimalPeriod_eq_of_iterate (by omega) ?_ ?_
      · rw [show minimalPeriod G.node x₀ - 2 = (minimalPeriod G.node x₀ - 3) + 1 by omega,
          iterate_succ_apply', G.ecpA_node_iterate x₀ _ (by omega)]
        have e1 : G.node^[minimalPeriod G.node x₀ - 3 + 2] x₀ ≠ G.node x₀ := by
          intro e
          rw [show minimalPeriod G.node x₀ - 3 + 2 = (minimalPeriod G.node x₀ - 2) + 1 by omega,
            iterate_succ_apply'] at e
          exact G.node_iterate_ne x₀ _ (by omega) (by omega) (G.node_injective e)
        have e2 : G.node (G.node^[minimalPeriod G.node x₀ - 3 + 2] x₀) = x₀ := by
          rw [← iterate_succ_apply' G.node,
            show (minimalPeriod G.node x₀ - 3 + 2).succ = minimalPeriod G.node x₀ by omega,
            G.node_iterate_minimalPeriod]
        simp only [ecpAMap, ecpANode, e1, e2, ↓reduceIte]
      · intro i hi hin
        rw [G.ecpA_node_iterate x₀ i (by omega)]
        intro e
        rw [iterate_add_apply] at e
        have : G.node^[i] (G.node^[2] x₀) = G.node^[0] (G.node^[2] x₀) := e
        have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := G.node) (x := G.node^[2] x₀)
          (by rw [G.minimalPeriod_node_iterate]; omega)
          (by rw [G.minimalPeriod_node_iterate]; omega)).mp this
        omega
    have hc : (G.ecpA x₀).map.cpring (G.ecpA x₀).pt =
        (orbitList (G.ecpAMap x₀).node (G.node (G.node x₀))).reverse := by
      unfold cpring; rw [hnn]
    rw [hc]
    apply List.ext_getElem
    · rw [List.length_reverse, length_orbitList, hper, List.length_tail, List.length_tail,
        size_cpring]
      omega
    intro k h1 h2
    have hk : k + 2 < minimalPeriod G.node x₀ := by
      simp only [List.length_tail, size_cpring] at h2; omega
    rw [List.getElem_reverse, getElem_orbitList]
    simp only [length_orbitList, hper]
    rw [G.ecpA_node_iterate x₀ _ (by omega), List.getElem_tail, List.getElem_tail,
      G.getElem_cpring]
    congr 1
    omega
  · rw [ite_eq_right hl]
    have hf : G.face (G.edge x₀) = G.node x₀ := not_not.mp hl
    refine ((G.ecpA x₀).map.cpring_def _ ?_ ⟨?_, ?_⟩).symm.symm
    · rw [hpt, hf, G.head_cpring x₀]; rfl
    · by_cases hp : G.ProperCpring x₀
      · have h2 : (G.cpring x₀).length = 2 := by
          have := (G.size_long_cpring x₀).not.mp hl
          have := (G.size_proper_cpring x₀).mp hp
          omega
        have hd : (G.cpring x₀).drop 2 = [] := List.drop_of_length_le (by omega)
        rw [G.head_proper_cpring x₀ hp, hd]
        have hp' : ¬ x₀ = G.node x₀ := hp
        have hp'' : ¬ G.node x₀ = x₀ := fun e => hp' e.symm
        change List.IsChain _ [x₀, G.node x₀, x₀]
        simp [List.isChain_cons_cons, ecpA, ecpAMap, ecpANode, hp', hp'']
      · have hx : x₀ = G.node x₀ := not_not.mp hp
        have h1 : (G.cpring x₀).length = 1 := by
          have := (G.size_proper_cpring x₀).not.mp hp
          have := G.minimalPeriod_node_pos x₀
          rw [size_cpring] at *; omega
        have hc : G.cpring x₀ = [G.node x₀] := by
          rw [G.head_cpring x₀]
          have : (G.cpring x₀).tail = [] := by
            rw [← List.length_eq_zero_iff, List.length_tail, h1]
          rw [this]
        rw [hc]
        change List.IsChain _ [G.node x₀, G.node x₀]
        simp [List.isChain_cons_cons, ecpA, ecpAMap, ecpANode, ← hx]
    · exact List.nodup_reverse.mpr (G.cpring_uniq x₀)

/-- Gonthier's `size_cpring_ecpA`: `length (cpring (ecpA x₀)) = sub2ifgt2 (length (cpring x₀))`. -/
theorem size_cpring_ecpA :
    ((G.ecpA x₀).map.cpring (G.ecpA x₀).pt).length = sub2ifgt2 (G.cpring x₀).length := by
  classical
  rw [cpring_ecpA]
  by_cases hl : G.LongCpring x₀
  · rw [ite_eq_left hl, List.length_tail, List.length_tail]
    have := (G.size_long_cpring x₀).mp hl
    obtain ⟨m, hm⟩ : ∃ m, (G.cpring x₀).length = m + 3 := ⟨_, (Nat.sub_add_cancel this).symm⟩
    rw [hm]; rfl
  · rw [ite_eq_right hl]
    have := (G.size_long_cpring x₀).not.mp hl
    interval_cases h : (G.cpring x₀).length <;> rfl

theorem not_mem_cpring_node_iterate {x : G.Dart} (hx : x ∉ G.cpring x₀) (k : ℕ) :
    G.node^[k] x ∉ G.cpring x₀ := fun h => hx ((G.mem_cpring x₀ x).mpr
  (cnode_trans ((G.mem_cpring x₀ _).mp h)
    (cnode_symm ((G.cnode_iff_exists_iterate).mpr ⟨k, rfl⟩))))

theorem node_iterate_comm {H : Hypermap} (f : G.Dart → H.Dart)
    (hf : ∀ z, z ∉ G.cpring x₀ → H.node (f z) = f (G.node z)) {x : G.Dart}
    (hx : x ∉ G.cpring x₀) (k : ℕ) : H.node^[k] (f x) = f (G.node^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, hf _ (G.not_mem_cpring_node_iterate x₀ hx k),
      iterate_succ_apply']

theorem not_mem_cpring_of_comm {H : Hypermap} (u : H.Dart) (f : G.Dart → H.Dart)
    (hf : ∀ z, z ∉ G.cpring x₀ → H.node (f z) = f (G.node z)) (hu : ∀ z, f z ≠ u)
    {x : G.Dart} (hx : x ∉ G.cpring x₀) : f x ∉ H.cpring u := by
  intro h
  obtain ⟨k, hk⟩ := (H.cnode_iff_exists_iterate).mp (cnode_symm ((H.mem_cpring u _).mp h))
  rw [G.node_iterate_comm x₀ f hf hx] at hk
  exact hu _ hk

theorem node_mem_cpring : G.node x₀ ∈ G.cpring x₀ := by
  rw [G.head_cpring x₀]; exact List.mem_cons_self

theorem self_mem_cpring : x₀ ∈ G.cpring x₀ := (G.mem_cpring x₀ x₀).mpr (cnode_refl _ _)

theorem face_edge_mem_cpring : G.face (G.edge x₀) ∈ G.cpring x₀ :=
  (G.mem_cpring x₀ _).mpr (cnode_symm (by
    have := G.cnode_node (G.face (G.edge x₀))
    rwa [G.node_face_edge] at this))

end Hypermap

namespace Hypermap

/-! ### Maps of construction programs -/

theorem cpmap0_plain : cpmap0.Plain := by
  intro x; cases x <;> exact ⟨rfl, nofun⟩

theorem cpmap0_cubic : cpmap0.Quasicubic (cpmap0.cpring true).reverse := by
  intro x hx
  rw [cpring0] at hx
  cases x <;> simp at hx

theorem cpmap0_connected : cpmap0.Connected := by
  refine cpmap0.connected_of_eqvGen true ?_
  intro x
  cases x
  · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  · exact Relation.EqvGen.refl _

theorem cpmap0_cface {x y : cpmap0.Dart} : cpmap0.cface x y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := cface_iff_exists_iterate.mp h
    exact (iterate_fixed (f := cpmap0.face) (x := x) rfl k).symm
  · rintro rfl; exact cface_refl _ _

theorem cpmap0_bridgeless : cpmap0.Bridgeless := by
  intro x h
  have := cpmap0_cface.mp h
  cases x <;> exact absurd this nofun

theorem cpmap0_planar : cpmap0.Planar := by
  rw [planar_iff_cpring cpmap0 true cpmap0_plain cpmap0_cubic cpmap0_connected, cpring0]
  have h1 : cpmap0.facePerm = 1 := by ext; rfl
  rw [h1, numOrbits_one, Nat.card_eq_fintype_card]
  rfl

theorem _root_.MetaMathlibExt.FourColor.cpmap_cons_r (n : ℕ) (cp : Cprog) :
    cpmap (.r n :: cp) = (cpmap cp).map.ecpR (cpmap cp).pt n := rfl

theorem _root_.MetaMathlibExt.FourColor.cpmap_cons_y (cp : Cprog) :
    cpmap (.y :: cp) = (cpmap cp).map.ecpY (cpmap cp).pt := rfl

theorem _root_.MetaMathlibExt.FourColor.cpmap_cons_h (cp : Cprog) :
    cpmap (.h :: cp) = (cpmap cp).map.ecpH (cpmap cp).pt := rfl

theorem _root_.MetaMathlibExt.FourColor.cpmap_cons_u (cp : Cprog) :
    cpmap (.u :: cp) = (cpmap cp).map.ecpU (cpmap cp).pt := rfl

/-- **Ring size of a cubic program** (Gonthier's `size_ring_cpmap`, for the steps of cubic
programs): `length (cpring (cpmap cp)) = cprsize cp`. -/
theorem size_ring_cpmap_of_cubic {cp : Cprog} (hcp : cubicProg cp = true) :
    ((cpmap cp).map.cpring (cpmap cp).pt).length = cprsize cp := by
  induction cp with
  | nil => rw [show cpmap [] = ⟨cpmap0, true⟩ from rfl]; simp [cpring0, cprsize]
  | cons s cp ih =>
    cases s <;> simp only [cubicProg, Bool.false_eq_true] at hcp
    · rw [cpmap_cons_r, size_cpring_ecpR, ih hcp]; rfl
    · rw [cpmap_cons_y, size_cpring_ecpY, ih hcp]; rfl
    · rw [cpmap_cons_h, size_cpring_ecpH, ih hcp]; rfl
    · rw [cpmap_cons_u, size_cpring_ecpU, ih hcp]; rfl

theorem _root_.MetaMathlibExt.FourColor.cpmap_cons_r' (cp : Cprog) :
    cpmap (.r' :: cp) = (cpmap cp).map.ecpR' (cpmap cp).pt := rfl

theorem _root_.MetaMathlibExt.FourColor.cpmap_cons_k (cp : Cprog) :
    cpmap (.k :: cp) = (cpmap cp).map.ecpK (cpmap cp).pt := rfl

theorem _root_.MetaMathlibExt.FourColor.cpmap_cons_a (cp : Cprog) :
    cpmap (.a :: cp) = (cpmap cp).map.ecpA (cpmap cp).pt := rfl

/-- **Ring size of a program** (Gonthier's `size_ring_cpmap`):
`length (cpring (cpmap cp)) = cprsize cp`. -/
theorem size_ring_cpmap (cp : Cprog) :
    ((cpmap cp).map.cpring (cpmap cp).pt).length = cprsize cp := by
  induction cp with
  | nil => rw [show cpmap [] = ⟨cpmap0, true⟩ from rfl]; simp [cpring0, cprsize]
  | cons s cp ih =>
    cases s
    · rw [cpmap_cons_r, size_cpring_ecpR, ih]; rfl
    · rw [cpmap_cons_r', ecpR', size_cpring_ecpR, ih]; rfl
    · rw [cpmap_cons_y, size_cpring_ecpY, ih]; rfl
    · rw [cpmap_cons_h, size_cpring_ecpH, ih]; rfl
    · rw [cpmap_cons_u, size_cpring_ecpU, ih]; rfl
    · rw [cpmap_cons_k, size_cpring_ecpK, ih]; rfl
    · rw [cpmap_cons_a, size_cpring_ecpA, ih]; rfl

/-- Gonthier's `cpmap_proper`: the ring of the map of a cubic program is proper. -/
theorem cpmap_proper {cp : Cprog} (hcp : cubicProg cp = true) :
    (cpmap cp).map.ProperCpring (cpmap cp).pt := by
  rw [size_proper_cpring, size_ring_cpmap_of_cubic hcp]
  induction cp with
  | nil => simp [cprsize]
  | cons s cp ih =>
    cases s <;> simp only [cubicProg, Bool.false_eq_true] at hcp <;>
      simp only [cprsize] <;> have := ih hcp <;> omega

/-- Gonthier's `cfmap_long`: the ring of the map of a configuration program is long. -/
theorem cfmap_long {cp : Cprog} (hcp : configProg cp = true) :
    (cpmap cp).map.LongCpring (cpmap cp).pt := by
  rw [size_long_cpring, size_ring_cpmap_of_cubic (cubicProg_of_configProg hcp)]
  induction cp with
  | nil => simp [configProg] at hcp
  | cons s cp ih =>
    cases s
    · simp only [configProg] at hcp; simp only [cprsize]; exact ih hcp
    · simp [configProg] at hcp
    · rcases cp with _ | ⟨s', cp⟩
      · simp [cprsize]
      · have : configProg (s' :: cp) = true := by
          simpa [configProg] using hcp
        have := ih this
        simp only [cprsize] at this ⊢
        omega
    · simp only [configProg] at hcp; simp only [cprsize]; exact ih hcp
    all_goals simp [configProg] at hcp

/-- Gonthier's `cpmap_plain`: the map of a cubic program is plain. -/
theorem cpmap_plain {cp : Cprog} (hcp : cubicProg cp = true) : (cpmap cp).map.Plain := by
  induction cp with
  | nil => exact cpmap0_plain
  | cons s cp ih =>
    cases s <;> simp only [cubicProg, Bool.false_eq_true] at hcp
    · exact ih hcp
    · exact (cpmap cp).map.plain_ecpY _ (ih hcp)
    · exact (cpmap cp).map.plain_ecpH _ (ih hcp)
    · exact (cpmap cp).map.plain_ecpU _ (ih hcp)

/-- Gonthier's `cpmap_cubic`: the map of a cubic program is quasicubic with respect to its
reversed ring. -/
theorem cpmap_cubic {cp : Cprog} (hcp : cubicProg cp = true) :
    (cpmap cp).map.Quasicubic ((cpmap cp).map.cpring (cpmap cp).pt).reverse := by
  induction cp with
  | nil => exact cpmap0_cubic
  | cons s cp ih =>
    cases s <;> simp only [cubicProg, Bool.false_eq_true] at hcp
    · exact (cpmap cp).map.cubic_ecpR _ _ (ih hcp)
    · exact (cpmap cp).map.cubic_ecpY _ (ih hcp)
    · exact (cpmap cp).map.cubic_ecpH _ (ih hcp)
    · exact (cpmap cp).map.cubic_ecpU _ (ih hcp)

/-- Gonthier's `cpmap_connected`: the map of a cubic program is connected. -/
theorem cpmap_connected {cp : Cprog} (hcp : cubicProg cp = true) : (cpmap cp).map.Connected := by
  induction cp with
  | nil => exact cpmap0_connected
  | cons s cp ih =>
    cases s <;> simp only [cubicProg, Bool.false_eq_true] at hcp
    · exact ih hcp
    · exact (cpmap cp).map.connected_ecpY _ (ih hcp)
    · exact (cpmap cp).map.connected_ecpH _ (ih hcp)
    · exact (cpmap cp).map.connected_ecpU _ (ih hcp)

/-- Gonthier's `cpmap_bridgeless`: the map of a cubic program is bridgeless. -/
theorem cpmap_bridgeless {cp : Cprog} (hcp : cubicProg cp = true) :
    (cpmap cp).map.Bridgeless := by
  induction cp with
  | nil => exact cpmap0_bridgeless
  | cons s cp ih =>
    cases s <;> simp only [cubicProg, Bool.false_eq_true] at hcp
    · exact ih hcp
    · exact (cpmap cp).map.bridgeless_ecpY _ (ih hcp)
    · exact (cpmap cp).map.bridgeless_ecpH _ (ih hcp) (cpmap_proper hcp)
    · exact (cpmap cp).map.bridgeless_ecpU _ (ih hcp)

/-- Gonthier's `cpmap_planar`: the map of a cubic program is planar. -/
theorem cpmap_planar {cp : Cprog} (hcp : cubicProg cp = true) : (cpmap cp).map.Planar := by
  induction cp with
  | nil => exact cpmap0_planar
  | cons s cp ih =>
    cases s <;> simp only [cubicProg, Bool.false_eq_true] at hcp
    · exact ih hcp
    · exact (cpmap cp).map.planar_ecpY _ (ih hcp) (cpmap_plain hcp) (cpmap_cubic hcp)
        (cpmap_connected hcp)
    · exact (cpmap cp).map.planar_ecpH _ (ih hcp) (cpmap_plain hcp) (cpmap_cubic hcp)
        (cpmap_connected hcp)
    · exact (cpmap cp).map.planar_ecpU _ (ih hcp) (cpmap_plain hcp) (cpmap_cubic hcp)
        (cpmap_connected hcp)

theorem _root_.MetaMathlibExt.FourColor.cpker_cons_r (n : ℕ) (cp : Cprog) :
    cpker (.r n :: cp) = cpker cp := rfl

theorem _root_.MetaMathlibExt.FourColor.cpker_cons_y (cp : Cprog) :
    cpker (.y :: cp) = (cpker cp).map ((cpmap cp).map.icpY (cpmap cp).pt) := rfl

theorem _root_.MetaMathlibExt.FourColor.cpker_cons_h {cp : Cprog}
    (hp : (cpmap cp).map.ProperCpring (cpmap cp).pt) :
    cpker (.h :: cp) = ((cpmap cp).pt :: cpker cp).map ((cpmap cp).map.icpH (cpmap cp).pt) := by
  have e := (cpmap cp).map.head_proper_cpring _ hp
  change (match (cpmap cp).map.cpring (cpmap cp).pt with
    | _ :: x :: _ => (x :: cpker cp).map ((cpmap cp).map.icpH (cpmap cp).pt)
    | _ => []) = _
  rw [e]

/-- Gonthier's `size_cpker`: the kernel of a configuration program has one dart per `h` step. -/
theorem size_cpker {cp : Cprog} (hcp : configProg cp = true) :
    (cpker cp).length = cpksize cp := by
  induction cp with
  | nil => simp [configProg] at hcp
  | cons s cp ih =>
    cases s
    · simp only [configProg] at hcp
      change (cpker cp).length = _
      rw [ih hcp]; rfl
    · simp [configProg] at hcp
    · rcases cp with _ | ⟨s', cp⟩
      · rfl
      · have hcp' : configProg (s' :: cp) = true := by simpa [configProg] using hcp
        change ((cpker (s' :: cp)).map
          ((cpmap (s' :: cp)).map.icpY (cpmap (s' :: cp)).pt)).length = _
        rw [List.length_map, ih hcp']; rfl
    · simp only [configProg] at hcp
      rw [cpker_cons_h (cpmap_proper (cubicProg_of_configProg hcp))]
      erw [List.length_map, List.length_cons, ih hcp]
      rfl
    all_goals simp [configProg] at hcp

theorem cpmap0_simple : cpmap0.Simple (cpmap0.cpring true ++ []) := by
  rw [cpring0, List.append_nil, simple_cons, simple_cons]
  refine ⟨?_, ?_, List.Pairwise.nil⟩
  · rintro ⟨y, hy, h⟩
    simp only [List.mem_singleton] at hy
    subst hy
    exact absurd (cpmap0_cface.mp h) nofun
  · rintro ⟨y, hy, -⟩; simp at hy

theorem cpmap0_cover (u : cpmap0.Dart) : cpmap0.fband (cpmap0.cpring true ++ []) u := by
  rw [cpring0, List.append_nil]
  refine ⟨u, ?_, cface_refl _ _⟩
  cases u
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Gonthier's `cpmap_simple`: the ring of the map of a configuration program, followed by its
kernel, is face-simple. -/
theorem cpmap_simple {cp : Cprog} (hcp : configProg cp = true) :
    (cpmap cp).map.Simple ((cpmap cp).map.cpring (cpmap cp).pt ++ cpker cp) := by
  induction cp with
  | nil => simp [configProg] at hcp
  | cons s cp ih =>
    cases s
    · simp only [configProg] at hcp
      rename_i n
      change (cpmap cp).map.Simple
        (((cpmap cp).map.ecpR (cpmap cp).pt n).map.cpring
          ((cpmap cp).map.ecpR (cpmap cp).pt n).pt ++ cpker cp)
      have h := (cpmap cp).map.cpring_ecpR (cpmap cp).pt n
      change (cpmap cp).map.cpring _ = _ at h
      rw [h, simple_of_perm _ ((rot_perm _ _).append_right _)]
      exact ih hcp
    · simp [configProg] at hcp
    · rcases cp with _ | ⟨s', cp⟩
      · exact cpmap0.simple_ecpY_step true [] cpmap0_simple
      · have hcp' : configProg (s' :: cp) = true := by simpa [configProg] using hcp
        exact (cpmap (s' :: cp)).map.simple_ecpY_step _ _ (ih hcp')
    · simp only [configProg] at hcp
      have hp := cpmap_proper (cubicProg_of_configProg hcp)
      rw [cpker_cons_h hp]
      exact (cpmap cp).map.simple_ecpH_step _ hp _ (ih hcp)
    all_goals simp [configProg] at hcp

/-- Gonthier's `cpmap_cover`: the faces of the ring and of the kernel of the map of a
configuration program cover the map. -/
theorem cpmap_cover {cp : Cprog} (hcp : configProg cp = true) (u : (cpmap cp).map.Dart) :
    (cpmap cp).map.fband ((cpmap cp).map.cpring (cpmap cp).pt ++ cpker cp) u := by
  induction cp with
  | nil => simp [configProg] at hcp
  | cons s cp ih =>
    cases s
    · simp only [configProg] at hcp
      rename_i n
      change (cpmap cp).map.fband
        (((cpmap cp).map.ecpR (cpmap cp).pt n).map.cpring
          ((cpmap cp).map.ecpR (cpmap cp).pt n).pt ++ cpker cp) u
      have h := (cpmap cp).map.cpring_ecpR (cpmap cp).pt n
      change (cpmap cp).map.cpring _ = _ at h
      rw [h]
      exact (fband_of_perm ((rot_perm _ _).append_right _) _).mpr (ih hcp u)
    · simp [configProg] at hcp
    · rcases cp with _ | ⟨s', cp⟩
      · exact cpmap0.cover_ecpY_step true [] cpmap0_cover u
      · have hcp' : configProg (s' :: cp) = true := by simpa [configProg] using hcp
        exact (cpmap (s' :: cp)).map.cover_ecpY_step _ _ (ih hcp') u
    · simp only [configProg] at hcp
      have hp := cpmap_proper (cubicProg_of_configProg hcp)
      rw [cpker_cons_h hp]
      exact (cpmap cp).map.cover_ecpH_step _ hp _ (ih hcp) u
    all_goals simp [configProg] at hcp

/-! ### Injecting a map into the maps of longer programs -/

/-- The injection of the darts of `cpmap cp` into those of `cpmap (s :: cp)` (one step of
Gonthier's `injcp`): `icpY`, `icpH`, `icpU`, `icpK` for the steps that add darts, and the
identity for the others. -/
noncomputable def _root_.MetaMathlibExt.FourColor.injcpStep :
    (s : CpStep) → (cp : Cprog) → (cpmap cp).map.Dart → (cpmap (s :: cp)).map.Dart
  | .y, cp, x => (cpmap cp).map.icpY (cpmap cp).pt x
  | .h, cp, x => (cpmap cp).map.icpH (cpmap cp).pt x
  | .u, cp, x => (cpmap cp).map.icpU (cpmap cp).pt x
  | .k, cp, x => (cpmap cp).map.icpK (cpmap cp).pt x
  | .r _, _, x => x
  | .r', _, x => x
  | .a, _, x => x

/-- **Injection into a longer program** (Gonthier's `injcp`): the darts of `cpmap cp₂` inject
into those of `cpmap (cp₁.reverseAux cp₂)`, step by step. -/
noncomputable def _root_.MetaMathlibExt.FourColor.injcp :
    (cp₁ cp₂ : Cprog) → (cpmap cp₂).map.Dart → (cpmap (cp₁.reverseAux cp₂)).map.Dart
  | [], _, x => x
  | s :: cp₁, cp₂, x => injcp cp₁ (s :: cp₂) (injcpStep s cp₂ x)

theorem injcpStep_inj (s : CpStep) (cp : Cprog) : Function.Injective (injcpStep s cp) := by
  cases s <;> intro x y h
  all_goals first
    | exact h
    | exact (EcpDart.icp_injective (EcpDart.icp_injective h))
    | exact (EcpDart.icp_injective (EcpDart.icp_injective (EcpDart.icp_injective h)))
    | exact EcpDart.icp_injective h

/-- Gonthier's `injcp_inj`. -/
theorem injcp_inj (cp₁ cp₂ : Cprog) : Function.Injective (injcp cp₁ cp₂) := by
  induction cp₁ generalizing cp₂ with
  | nil => exact fun _ _ h => h
  | cons s cp₁ ih => exact fun x y h => injcpStep_inj s cp₂ (ih (s :: cp₂) h)

theorem sub_cface_injcpStep (s : CpStep) (cp : Cprog) {x y : (cpmap cp).map.Dart}
    (h : (cpmap cp).map.cface x y) :
    (cpmap (s :: cp)).map.cface (injcpStep s cp x) (injcpStep s cp y) := by
  cases s
  · exact h
  · exact h
  · exact ((cpmap cp).map.cface_icpY _ x y).mpr h
  · exact ((cpmap cp).map.cface_icpH _ x y).mpr h
  · exact ((cpmap cp).map.cface_icpU _ x y).mpr h
  · exact ((cpmap cp).map.cface_icpK _ x y).mpr h
  · exact (cpmap cp).map.sub_cface_icpA _ h

/-- Gonthier's `sub_cface_injcp`: the injection preserves `cface`. -/
theorem sub_cface_injcp (cp₁ cp₂ : Cprog) {x y : (cpmap cp₂).map.Dart}
    (h : (cpmap cp₂).map.cface x y) :
    (cpmap (cp₁.reverseAux cp₂)).map.cface (injcp cp₁ cp₂ x) (injcp cp₁ cp₂ y) := by
  induction cp₁ generalizing cp₂ with
  | nil => exact h
  | cons s cp₁ ih => exact ih (s :: cp₂) (sub_cface_injcpStep s cp₂ h)

theorem sub_adj_injcpStep (s : CpStep) (cp : Cprog) {x y : (cpmap cp).map.Dart}
    (h : (cpmap cp).map.adj x y) :
    (cpmap (s :: cp)).map.adj (injcpStep s cp x) (injcpStep s cp y) := by
  cases s
  · exact h
  · exact h
  · exact ((cpmap cp).map.adj_icpY _ x y).mpr h
  · exact ((cpmap cp).map.adj_icpH _ x y).mpr h
  · exact ((cpmap cp).map.adj_icpU _ x y).mpr h
  · exact (cpmap cp).map.sub_adj_icpK _ h
  · exact (cpmap cp).map.sub_adj_icpA _ h

/-- Gonthier's `sub_adj_injcp`: the injection preserves `adj`. -/
theorem sub_adj_injcp (cp₁ cp₂ : Cprog) {x y : (cpmap cp₂).map.Dart}
    (h : (cpmap cp₂).map.adj x y) :
    (cpmap (cp₁.reverseAux cp₂)).map.adj (injcp cp₁ cp₂ x) (injcp cp₁ cp₂ y) := by
  induction cp₁ generalizing cp₂ with
  | nil => exact h
  | cons s cp₁ ih => exact ih (s :: cp₂) (sub_adj_injcpStep s cp₂ h)

/-- A step of a cubic program is either a rotation or one of the steps `y`, `h`, `u`. -/
def _root_.MetaMathlibExt.FourColor.CpStep.IsCubic : CpStep → Prop
  | .r _ => True
  | .y => True
  | .h => True
  | .u => True
  | _ => False

theorem cubicProg_cons {s : CpStep} {cp : Cprog} (h : cubicProg (s :: cp) = true) :
    s.IsCubic ∧ cubicProg cp = true := by
  cases s <;> simp_all [cubicProg, CpStep.IsCubic]

theorem cface_injcpStep {s : CpStep} (hs : s.IsCubic) (cp : Cprog) (x y : (cpmap cp).map.Dart) :
    (cpmap (s :: cp)).map.cface (injcpStep s cp x) (injcpStep s cp y) ↔
      (cpmap cp).map.cface x y := by
  cases s <;> simp only [CpStep.IsCubic] at hs
  · exact Iff.rfl
  · exact (cpmap cp).map.cface_icpY _ x y
  · exact (cpmap cp).map.cface_icpH _ x y
  · exact (cpmap cp).map.cface_icpU _ x y

/-- Gonthier's `cface_injcp`: for a cubic program, the injection preserves and reflects
`cface`. -/
theorem cface_injcp {cp₁ : Cprog} (h : cubicProg cp₁ = true) (cp₂ : Cprog)
    (x y : (cpmap cp₂).map.Dart) :
    (cpmap (cp₁.reverseAux cp₂)).map.cface (injcp cp₁ cp₂ x) (injcp cp₁ cp₂ y) ↔
      (cpmap cp₂).map.cface x y := by
  induction cp₁ generalizing cp₂ with
  | nil => exact Iff.rfl
  | cons s cp₁ ih =>
    obtain ⟨hs, hcp⟩ := cubicProg_cons h
    exact (ih hcp (s :: cp₂) _ _).trans (cface_injcpStep hs cp₂ x y)

theorem adj_injcpStep {s : CpStep} (hs : s.IsCubic) (cp : Cprog) (x y : (cpmap cp).map.Dart) :
    (cpmap (s :: cp)).map.adj (injcpStep s cp x) (injcpStep s cp y) ↔
      (cpmap cp).map.adj x y := by
  cases s <;> simp only [CpStep.IsCubic] at hs
  · exact Iff.rfl
  · exact (cpmap cp).map.adj_icpY _ x y
  · exact (cpmap cp).map.adj_icpH _ x y
  · exact (cpmap cp).map.adj_icpU _ x y

/-- Gonthier's `adj_injcp`: for a cubic program, the injection preserves and reflects `adj`. -/
theorem adj_injcp {cp₁ : Cprog} (h : cubicProg cp₁ = true) (cp₂ : Cprog)
    (x y : (cpmap cp₂).map.Dart) :
    (cpmap (cp₁.reverseAux cp₂)).map.adj (injcp cp₁ cp₂ x) (injcp cp₁ cp₂ y) ↔
      (cpmap cp₂).map.adj x y := by
  induction cp₁ generalizing cp₂ with
  | nil => exact Iff.rfl
  | cons s cp₁ ih =>
    obtain ⟨hs, hcp⟩ := cubicProg_cons h
    exact (ih hcp (s :: cp₂) _ _).trans (adj_injcpStep hs cp₂ x y)

theorem edge_injcpStep {s : CpStep} (hs : s.IsCubic) (cp : Cprog) (x : (cpmap cp).map.Dart) :
    (cpmap (s :: cp)).map.edge (injcpStep s cp x) = injcpStep s cp ((cpmap cp).map.edge x) := by
  cases s <;> simp only [CpStep.IsCubic] at hs <;> rfl

/-- Gonthier's `edge_injcp`: for a cubic program, the injection commutes with `edge`. -/
theorem edge_injcp {cp₁ : Cprog} (h : cubicProg cp₁ = true) (cp₂ : Cprog)
    (x : (cpmap cp₂).map.Dart) :
    (cpmap (cp₁.reverseAux cp₂)).map.edge (injcp cp₁ cp₂ x) =
      injcp cp₁ cp₂ ((cpmap cp₂).map.edge x) := by
  induction cp₁ generalizing cp₂ with
  | nil => rfl
  | cons s cp₁ ih =>
    obtain ⟨hs, hcp⟩ := cubicProg_cons h
    change (cpmap (cp₁.reverseAux (s :: cp₂))).map.edge
      (injcp cp₁ (s :: cp₂) (injcpStep s cp₂ x)) = injcp cp₁ (s :: cp₂) (injcpStep s cp₂ _)
    rw [ih hcp, edge_injcpStep hs]

theorem node_injcpStep {s : CpStep} (hs : s.IsCubic) (cp : Cprog) {x : (cpmap cp).map.Dart}
    (hx : x ∉ (cpmap cp).map.cpring (cpmap cp).pt) :
    (cpmap (s :: cp)).map.node (injcpStep s cp x) = injcpStep s cp ((cpmap cp).map.node x) := by
  have hn : x ≠ (cpmap cp).map.node (cpmap cp).pt := fun e =>
    hx (e ▸ (cpmap cp).map.node_mem_cpring _)
  have h0 : x ≠ (cpmap cp).pt := fun e => hx (e ▸ (cpmap cp).map.self_mem_cpring _)
  have hf : x ≠ (cpmap cp).map.face ((cpmap cp).map.edge (cpmap cp).pt) := fun e =>
    hx (e ▸ (cpmap cp).map.face_edge_mem_cpring _)
  cases s <;> simp only [CpStep.IsCubic] at hs
  · rfl
  · exact (cpmap cp).map.icpY_node _ hn h0
  · exact (cpmap cp).map.icpH_node _ hn h0 hf
  · exact (cpmap cp).map.icpU_node _ hn

theorem not_mem_cpring_injcpStep {s : CpStep} (hs : s.IsCubic) (cp : Cprog)
    {x : (cpmap cp).map.Dart} (hx : x ∉ (cpmap cp).map.cpring (cpmap cp).pt) :
    injcpStep s cp x ∉ (cpmap (s :: cp)).map.cpring (cpmap (s :: cp)).pt := by
  cases s <;> simp only [CpStep.IsCubic] at hs
  · rename_i n
    have h := (cpmap cp).map.cpring_ecpR (cpmap cp).pt n
    change (cpmap cp).map.cpring _ = _ at h
    change x ∉ (cpmap cp).map.cpring ((cpmap cp).map.ecpR (cpmap cp).pt n).pt
    rw [h, mem_rot]; exact hx
  · exact (cpmap cp).map.not_mem_cpring_of_comm _ ((cpmap cp).map.ecpY (cpmap cp).pt).pt
      ((cpmap cp).map.icpY (cpmap cp).pt)
      (fun z hz => node_injcpStep (s := .y) trivial cp hz) (fun _ => nofun) hx
  · exact (cpmap cp).map.not_mem_cpring_of_comm _ ((cpmap cp).map.ecpH (cpmap cp).pt).pt
      ((cpmap cp).map.icpH (cpmap cp).pt)
      (fun z hz => node_injcpStep (s := .h) trivial cp hz) (fun _ => nofun) hx
  · exact (cpmap cp).map.not_mem_cpring_of_comm _ ((cpmap cp).map.ecpU (cpmap cp).pt).pt
      ((cpmap cp).map.icpU (cpmap cp).pt)
      (fun z hz => node_injcpStep (s := .u) trivial cp hz) (fun _ => nofun) hx

/-- Gonthier's `node_injcp`: for a cubic program, the injection commutes with `node` off the
ring. -/
theorem node_injcp {cp₁ : Cprog} (h : cubicProg cp₁ = true) (cp₂ : Cprog)
    {x : (cpmap cp₂).map.Dart} (hx : x ∉ (cpmap cp₂).map.cpring (cpmap cp₂).pt) :
    (cpmap (cp₁.reverseAux cp₂)).map.node (injcp cp₁ cp₂ x) =
      injcp cp₁ cp₂ ((cpmap cp₂).map.node x) := by
  induction cp₁ generalizing cp₂ with
  | nil => rfl
  | cons s cp₁ ih =>
    obtain ⟨hs, hcp⟩ := cubicProg_cons h
    change (cpmap (cp₁.reverseAux (s :: cp₂))).map.node
      (injcp cp₁ (s :: cp₂) (injcpStep s cp₂ x)) = injcp cp₁ (s :: cp₂) (injcpStep s cp₂ _)
    rw [ih hcp (s :: cp₂) (not_mem_cpring_injcpStep hs cp₂ hx), node_injcpStep hs cp₂ hx]

/-- Gonthier's `cnode_injcp`: for a cubic program, the injection preserves and reflects `cnode`
off the ring. -/
theorem cnode_injcp {cp₁ : Cprog} (h : cubicProg cp₁ = true) (cp₂ : Cprog)
    {x : (cpmap cp₂).map.Dart} (hx : x ∉ (cpmap cp₂).map.cpring (cpmap cp₂).pt)
    (y : (cpmap cp₂).map.Dart) :
    (cpmap (cp₁.reverseAux cp₂)).map.cnode (injcp cp₁ cp₂ x) (injcp cp₁ cp₂ y) ↔
      (cpmap cp₂).map.cnode x y := by
  have hit : ∀ k, (cpmap (cp₁.reverseAux cp₂)).map.node^[k] (injcp cp₁ cp₂ x) =
      injcp cp₁ cp₂ ((cpmap cp₂).map.node^[k] x) :=
    (cpmap cp₂).map.node_iterate_comm _ (injcp cp₁ cp₂)
      (fun z hz => node_injcp h cp₂ hz) hx
  rw [cnode_iff_exists_iterate, cnode_iff_exists_iterate]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, injcp_inj cp₁ cp₂ ((hit k).symm.trans hk)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, hit k⟩

end Hypermap

end MetaMathlibExt.FourColor
