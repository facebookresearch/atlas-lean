/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.SafeSequences
import Mathlib.Tactic.FinCases

/-!
# Safe sequence tests

Concrete DAGs: the diamond with arcs `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3` (source `0`, sink `3`,
compressed), a five-node DAG with arcs `0 → 1`, `1 → 2`, `1 → 3`, `2 → 4`, `3 → 4` (node `1`
cuts every `0`-`4` path, arc `0 → 1` is unitary) and the path `0 → 1 → 2`. Checks: the `s`-`t`
DAG conditions, paths, cutnodes, cutnode sequences, extensions, path covers, safe and maximal
safe sequences, dominator-tree leaves and compression, with positive and negative instances,
and the characterizations instantiated.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Digraph.SafeSequences

open MathlibExt.Combinatorics.Digraph.SafeSequences Relation
open scoped List

/-- Arc relation of the diamond `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`. -/
def diamondArc (a b : Fin 4) : Bool :=
  ([(0, 1), (0, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)).contains (a, b)

/-- The diamond DAG with source `0` and sink `3`. -/
def diamond : Digraph (Fin 4) := ⟨fun a b => diamondArc a b = true⟩

instance : DecidableRel diamond.Adj := fun a b =>
  inferInstanceAs (Decidable (diamondArc a b = true))

/-- Arc relation of the DAG `0 → 1`, `1 → 2`, `1 → 3`, `2 → 4`, `3 → 4`. -/
def fiveArc (a b : Fin 5) : Bool :=
  ([(0, 1), (1, 2), (1, 3), (2, 4), (3, 4)] : List (Fin 5 × Fin 5)).contains (a, b)

/-- The five-node DAG with source `0` and sink `4`. -/
def five : Digraph (Fin 5) := ⟨fun a b => fiveArc a b = true⟩

instance : DecidableRel five.Adj := fun a b => inferInstanceAs (Decidable (fiveArc a b = true))

/-- Arc relation of the path `0 → 1 → 2`. -/
def path3Arc (a b : Fin 3) : Bool :=
  ([(0, 1), (1, 2)] : List (Fin 3 × Fin 3)).contains (a, b)

/-- The path DAG `0 → 1 → 2`. -/
def path3 : Digraph (Fin 3) := ⟨fun a b => path3Arc a b = true⟩

instance : DecidableRel path3.Adj := fun a b => inferInstanceAs (Decidable (path3Arc a b = true))

private theorem transGen_lt {n : ℕ} {G : Digraph (Fin n)} (h : ∀ a b, G.Adj a b → a < b)
    {a b : Fin n} (hab : TransGen G.Adj a b) : a < b := by
  induction hab with
  | single hab => exact h _ _ hab
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

private theorem isAcyclic_of_lt {n : ℕ} {G : Digraph (Fin n)} (h : ∀ a b, G.Adj a b → a < b) :
    G.IsAcyclic := fun v hv => lt_irrefl v (transGen_lt h hv)

private theorem safe_of_sublist {V : Type*} {G : Digraph V} {s t : V} (hG : IsSTDAG G s t)
    {X : List V} (v : V) (h : X <+ extension G s t v) : IsSafe G s t X :=
  ((isSafe_tfae hG X).out 1 3).mpr (⟨v, h⟩ : ∃ v, X <+ extension G s t v)

private theorem cut_left {V : Type*} {G : Digraph V} {a b : V} : IsCutnode G a b a :=
  fun _ hp => List.mem_of_mem_head? hp.2.1

private theorem cut_right {V : Type*} {G : Digraph V} {a b : V} : IsCutnode G a b b :=
  fun _ hp => List.mem_of_getLast? hp.2.2

/-- A set containing `a`, not `b`, and closed under arcs leaving its nodes other than `x`
witnesses that `x` is an `a`-`b` cutnode. -/
private theorem isCutnode_of_closed {V : Type*} {G : Digraph V} {a b x : V} (S : V → Prop)
    (ha : S a) (hb : ¬ S b) (hcl : ∀ y z, S y → y ≠ x → G.Adj y z → S z) :
    IsCutnode G a b x := by
  intro p hp
  by_contra hx
  obtain ⟨hc, hh, hl⟩ := hp
  have key : ∀ (l : List V) (c : V), (c :: l).IsChain G.Adj → S c → x ∉ c :: l →
      ∀ y ∈ c :: l, S y := by
    intro l
    induction l with
    | nil =>
      intro c _ hcS _ y hy
      rw [List.mem_singleton.mp hy]
      exact hcS
    | cons d r ih =>
      intro c hch hcS hxn y hy
      have hcd := (List.isChain_cons.mp hch).1 d rfl
      have hdS : S d := hcl c d hcS (fun e => hxn (by rw [← e]; exact List.mem_cons_self)) hcd
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hcS
      · exact ih d (List.isChain_cons.mp hch).2 hdS
          (fun h => hxn (List.mem_cons_of_mem _ h)) y hy
  cases p with
  | nil => simp at hh
  | cons c r =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact hb (key r c hc ha hx b (List.mem_of_getLast? hl))

/-! ### `s`-`t` DAGs and paths -/

theorem diamond_isSTDAG : IsSTDAG diamond 0 3 where
  isAcyclic := isAcyclic_of_lt (by decide)
  reach_source v := by
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (by decide)
    · exact ReflTransGen.single (by decide)
    · exact (ReflTransGen.single (b := 1) (by decide)).tail (by decide)
  reach_sink v := by
    fin_cases v
    · exact (ReflTransGen.single (b := 1) (by decide)).tail (by decide)
    · exact ReflTransGen.single (by decide)
    · exact ReflTransGen.single (by decide)
    · exact ReflTransGen.refl

/-- With sink `2` the diamond is no `s`-`t` DAG: node `3` does not reach `2`. -/
theorem diamond_not_isSTDAG : ¬ IsSTDAG diamond 0 2 := by
  intro h
  rcases ReflTransGen.cases_head (h.reach_sink 3) with h' | ⟨c, hc, -⟩
  · exact absurd h' (by decide)
  · revert hc; revert c; decide

theorem five_isSTDAG : IsSTDAG five 0 4 where
  isAcyclic := isAcyclic_of_lt (by decide)
  reach_source v := by
    have h01 : five.Adj 0 1 := by decide
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single h01
    · exact (ReflTransGen.single h01).tail (by decide)
    · exact (ReflTransGen.single h01).tail (by decide)
    · exact ((ReflTransGen.single h01).tail (c := 2) (by decide)).tail (by decide)
  reach_sink v := by
    have h24 : five.Adj 2 4 := by decide
    fin_cases v
    · exact ((ReflTransGen.single (b := 1) (by decide)).tail (c := 2) (by decide)).tail h24
    · exact (ReflTransGen.single (b := 2) (by decide)).tail h24
    · exact ReflTransGen.single h24
    · exact ReflTransGen.single (by decide)
    · exact ReflTransGen.refl

theorem path3_isSTDAG : IsSTDAG path3 0 2 where
  isAcyclic := isAcyclic_of_lt (by decide)
  reach_source v := by
    fin_cases v
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (by decide)
    · exact (ReflTransGen.single (b := 1) (by decide)).tail (by decide)
  reach_sink v := by
    fin_cases v
    · exact (ReflTransGen.single (b := 1) (by decide)).tail (by decide)
    · exact ReflTransGen.single (by decide)
    · exact ReflTransGen.refl

theorem diamond_path_013 : IsPath diamond 0 3 [0, 1, 3] := by
  refine ⟨?_, rfl, rfl⟩
  decide

theorem diamond_path_023 : IsPath diamond 0 3 [0, 2, 3] := by
  refine ⟨?_, rfl, rfl⟩
  decide

/-- `[0, 3]` is no path: there is no arc `0 → 3`. -/
theorem diamond_not_path_03 : ¬ IsPath diamond 0 3 [0, 3] := fun h => by
  have := h.1
  revert this
  decide

/-- `[1, 3]` is a path, but it starts at `1`, not `0`. -/
theorem diamond_not_path_13 : ¬ IsPath diamond 0 3 [1, 3] := fun h => by
  have := h.2.1
  revert this
  decide

theorem five_path_0124 : IsPath five 0 4 [0, 1, 2, 4] := by
  refine ⟨?_, rfl, rfl⟩
  decide

theorem five_path_0134 : IsPath five 0 4 [0, 1, 3, 4] := by
  refine ⟨?_, rfl, rfl⟩
  decide

theorem path3_path : IsPath path3 0 2 [0, 1, 2] := by
  refine ⟨?_, rfl, rfl⟩
  decide

/-! ### Cutnodes and cutnode sequences -/

/-- Node `1` lies on every `0`-`4` path of the five-node DAG. -/
theorem five_cut_1 : IsCutnode five 0 4 1 :=
  isCutnode_of_closed (fun y => y = 0 ∨ y = 1) (by decide) (by decide) (by decide)

/-- Node `1` also lies on every `0`-`2` path of the five-node DAG. -/
theorem five_cut_02_1 : IsCutnode five 0 2 1 :=
  isCutnode_of_closed (fun y => y = 0 ∨ y = 1) (by decide) (by decide) (by decide)

/-- Node `2` is no `0`-`4` cutnode: the path `0, 1, 3, 4` avoids it. -/
theorem five_not_cut_2 : ¬ IsCutnode five 0 4 2 := fun h => by
  have := h _ five_path_0134
  revert this
  decide

/-- Node `1` is no `0`-`3` cutnode of the diamond: the path `0, 2, 3` avoids it. -/
theorem diamond_not_cut_1 : ¬ IsCutnode diamond 0 3 1 := fun h => by
  have := h _ diamond_path_023
  revert this
  decide

/-- Node `1` is no `0`-`0` cutnode of the diamond: the path `[0]` avoids it. -/
theorem diamond_not_cut_00_1 : ¬ IsCutnode diamond 0 0 1 := fun h => by
  have := h [0] ⟨List.IsChain.singleton 0, rfl, rfl⟩
  revert this
  decide

theorem five_cutnodeSeq : cutnodeSeq five 0 2 = [0, 1, 2] := by
  have hp : IsPath five 0 2 [0, 1, 2] := ⟨by decide, rfl, rfl⟩
  rw [cutnodeSeq_eq_filter five_isSTDAG.isAcyclic hp]
  simp [cut_left, five_cut_02_1, cut_right]

theorem diamond_cutnodeSeq : cutnodeSeq diamond 0 3 = [0, 3] := by
  rw [cutnodeSeq_eq_filter diamond_isSTDAG.isAcyclic diamond_path_013]
  simp [cut_left, diamond_not_cut_1, cut_right]

/-! ### Extensions -/

theorem diamond_extension_1 : extension diamond 0 3 1 = [0, 1, 3] := by
  rw [extension_eq_filter diamond_isSTDAG diamond_path_013 (by decide)]
  simp [cut_left, cut_right]

theorem diamond_extension_2 : extension diamond 0 3 2 = [0, 2, 3] := by
  rw [extension_eq_filter diamond_isSTDAG diamond_path_023 (by decide)]
  simp [cut_left, cut_right]

/-- The extension of the source is `[0, 3]`: node `1` is neither a `0`-`0` nor a `0`-`3`
cutnode. -/
theorem diamond_extension_0 : extension diamond 0 3 0 = [0, 3] := by
  rw [extension_eq_filter diamond_isSTDAG diamond_path_013 (by decide)]
  simp [cut_left, cut_right, diamond_not_cut_00_1, diamond_not_cut_1]

theorem five_extension_2 : extension five 0 4 2 = [0, 1, 2, 4] := by
  rw [extension_eq_filter five_isSTDAG five_path_0124 (by decide)]
  simp [cut_left, cut_right, five_cut_02_1]

theorem five_mem_extension : (1 : Fin 5) ∈ extension five 0 4 3 :=
  (mem_extension five_isSTDAG).mpr (Or.inl (isCutnode_of_closed (fun y => y = 0 ∨ y = 1)
    (by decide) (by decide) (by decide)))

/-! ### Path covers and safety -/

/-- The two paths of the diamond form a path cover. -/
theorem diamond_cover : IsPathCoverOf diamond 0 3 Set.univ {[0, 1, 3], [0, 2, 3]} := by
  refine ⟨?_, fun v _ => ?_⟩
  · rintro p (rfl | rfl)
    · exact diamond_path_013
    · exact diamond_path_023
  · fin_cases v
    · exact ⟨[0, 1, 3], by simp, by decide⟩
    · exact ⟨[0, 1, 3], by simp, by decide⟩
    · exact ⟨[0, 2, 3], by simp, by decide⟩
    · exact ⟨[0, 1, 3], by simp, by decide⟩

/-- The path `0, 1, 3` alone misses node `2`. -/
theorem diamond_not_cover : ¬ IsPathCoverOf diamond 0 3 Set.univ {[0, 1, 3]} := by
  rintro ⟨-, h⟩
  obtain ⟨p, hp, h2⟩ := h 2 trivial
  rw [Set.mem_singleton_iff] at hp
  subst hp
  revert h2
  decide

/-- The path `0, 1, 3` alone covers the node set `{1}`. -/
theorem diamond_cover_1 : IsPathCoverOf diamond 0 3 {1} {[0, 1, 3]} := by
  refine ⟨fun p hp => ?_, fun v hv => ⟨[0, 1, 3], rfl, ?_⟩⟩
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    exact diamond_path_013
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    decide

theorem diamond_safeFor_1 : IsSafeFor diamond 0 3 {1} [0, 1, 3] :=
  ((isSafeFor_tfae diamond_isSTDAG {1} [0, 1, 3]).out 1 3).mpr
    (⟨1, rfl, by rw [diamond_extension_1]⟩ :
      ∃ v ∈ ({1} : Set (Fin 4)), [0, 1, 3] <+ extension diamond 0 3 v)

/-- `[1]` is not safe for covers of `{2}`: the path `0, 2, 3` covers `2` and avoids `1`. -/
theorem diamond_not_safeFor_2 : ¬ IsSafeFor diamond 0 3 {2} [1] := by
  intro h
  have hc : IsPathCoverOf diamond 0 3 {2} {[0, 2, 3]} := by
    refine ⟨fun p hp => ?_, fun v hv => ⟨[0, 2, 3], rfl, ?_⟩⟩
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      exact diamond_path_023
    · rw [Set.mem_singleton_iff] at hv
      subst hv
      decide
  obtain ⟨p, hp, hsub⟩ := h _ hc
  rw [Set.mem_singleton_iff] at hp
  subst hp
  revert hsub
  decide

theorem diamond_safe_013 : IsSafe diamond 0 3 [0, 1, 3] :=
  safe_of_sublist diamond_isSTDAG 1 (by rw [diamond_extension_1])

theorem diamond_safe_03 : IsSafe diamond 0 3 [0, 3] :=
  safe_of_sublist diamond_isSTDAG 1 (by rw [diamond_extension_1]; decide)

/-- Every `0`-`3` path through node `1` contains `[0, 1, 3]`. -/
theorem diamond_through_1 (p : List (Fin 4)) (hp : IsPath diamond 0 3 p)
    (h1 : (1 : Fin 4) ∈ p) : [0, 1, 3] <+ p := by
  rw [← diamond_extension_1, extension_eq_filter diamond_isSTDAG hp h1]
  exact List.filter_sublist

/-- `[1, 2]` is not safe: the cover by both paths has no path through `1` and then `2`. -/
theorem diamond_not_safe_12 : ¬ IsSafe diamond 0 3 [1, 2] := by
  intro h
  obtain ⟨p, hp, hsub⟩ := h _ diamond_cover
  rcases hp with rfl | rfl
  · revert hsub; decide
  · revert hsub; decide

/-! ### Dominator-tree leaves, compression and maximal safe sequences -/

theorem diamond_sourceLeaf_1 : IsSourceDomLeaf diamond 0 1 := by
  intro v hv
  fin_cases v
  · exact absurd (hv [0] ⟨List.IsChain.singleton 0, rfl, rfl⟩) (by decide)
  · rfl
  · exact absurd (hv [0, 2] ⟨by decide, rfl, rfl⟩) (by decide)
  · exact absurd (hv _ diamond_path_023) (by decide)

theorem diamond_sinkLeaf_1 : IsSinkDomLeaf diamond 3 1 := by
  intro v hv
  fin_cases v
  · exact absurd (hv _ diamond_path_023) (by decide)
  · rfl
  · exact absurd (hv [2, 3] ⟨by decide, rfl, rfl⟩) (by decide)
  · exact absurd (hv [3] ⟨List.IsChain.singleton 3, rfl, rfl⟩) (by decide)

/-- The source `s`-dominates node `1`, so it is no leaf of the `s`-dominator tree. -/
theorem diamond_not_sourceLeaf_0 : ¬ IsSourceDomLeaf diamond 0 0 := fun h =>
  absurd (h 1 cut_left) (by decide)

/-- The sink `t`-dominates node `1`, so it is no leaf of the `t`-dominator tree. -/
theorem diamond_not_sinkLeaf_3 : ¬ IsSinkDomLeaf diamond 3 3 := fun h =>
  absurd (h 1 cut_right) (by decide)

theorem diamond_isCompressed : IsCompressed diamond := by
  unfold IsCompressed
  decide

/-- The arc `0 → 1` of the five-node DAG is unitary. -/
theorem five_not_isCompressed : ¬ IsCompressed five := by
  unfold IsCompressed
  decide

theorem path3_not_isCompressed : ¬ IsCompressed path3 := by
  unfold IsCompressed
  decide

theorem diamond_maximal_013 : IsMaximalSafe diamond 0 3 [0, 1, 3] := by
  rw [← diamond_extension_1]
  exact (isMaximalSafe_extension_iff diamond_isSTDAG diamond_isCompressed 1).mpr
    ⟨diamond_sourceLeaf_1, diamond_sinkLeaf_1⟩

/-- `[0, 3]` is safe but not maximal: it is a proper sublist of the safe `[0, 1, 3]`. -/
theorem diamond_not_maximal_03 : ¬ IsMaximalSafe diamond 0 3 [0, 3] := fun h =>
  absurd (h.2 _ diamond_safe_013 (by decide)) (by decide)

/-- The extension of the source is not maximal, and the source is no common leaf. -/
theorem diamond_extension_0_not_maximal : ¬ IsMaximalSafe diamond 0 3 (extension diamond 0 3 0) :=
  fun h => diamond_not_sourceLeaf_0
    ((isMaximalSafe_extension_iff diamond_isSTDAG diamond_isCompressed 0).mp h).1

theorem diamond_maximal_iff : IsMaximalSafe diamond 0 3 [0, 2, 3] ↔
    ∃ u, IsSourceDomLeaf diamond 0 u ∧ IsSinkDomLeaf diamond 3 u ∧
      [0, 2, 3] = extension diamond 0 3 u :=
  isMaximalSafe_iff_exists_leaf diamond_isSTDAG diamond_isCompressed _

theorem diamond_extension_ne : extension diamond 0 3 2 ≠ extension diamond 0 3 1 := fun h =>
  absurd (extension_injective_of_leaf diamond_isSTDAG diamond_sourceLeaf_1 diamond_sinkLeaf_1 h)
    (by decide)

/-- In the uncompressed path `0 → 1 → 2` the extension `[0, 1, 2]` of node `1` is maximal
safe although `1` `s`-dominates `2`. -/
theorem path3_maximal : IsMaximalSafe path3 0 2 [0, 1, 2] := by
  have hcov : IsPathCoverOf path3 0 2 Set.univ {[0, 1, 2]} := by
    refine ⟨fun p hp => ?_, fun v _ => ⟨[0, 1, 2], rfl, ?_⟩⟩
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      exact path3_path
    · fin_cases v <;> decide
  refine ⟨fun P hP => ?_, fun Y hY hsub => ?_⟩
  · have hext : extension path3 0 2 1 = [0, 1, 2] := by
      rw [extension_eq_filter path3_isSTDAG path3_path (by decide)]
      simp [cut_left, cut_right]
    exact safe_of_sublist path3_isSTDAG 1 (by rw [hext]) P hP
  · obtain ⟨p, hp, hYp⟩ := hY _ hcov
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact hYp.antisymm hsub

theorem path3_not_sourceLeaf_1 : ¬ IsSourceDomLeaf path3 0 1 := fun h =>
  absurd (h 2 (isCutnode_of_closed (fun y => y = 0 ∨ y = 1) (by decide) (by decide)
    (by decide))) (by decide)

end MathlibExtTest.Combinatorics.Digraph.SafeSequences
