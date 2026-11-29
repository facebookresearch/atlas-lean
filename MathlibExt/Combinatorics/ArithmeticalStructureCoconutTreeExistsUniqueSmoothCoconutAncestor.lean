/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTreeCoconutSmoothLeaf
public import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTreeCoconutSmoothPath
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Nat.Find
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutCount
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutSubdivision
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTree
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutTwoLeaves
import MathlibExt.Combinatorics.ArithmeticalStructureCoconutUnsmoothedLeaves
import MathlibExt.Combinatorics.ArithmeticalStructureStar
import MathlibExt.Combinatorics.EuclideanChainLength

/-!
# Unique smooth ancestor of a coconut arithmetical structure

An arithmetical structure on `CT(p, s)` with all leaf `d`-labels at least two
has exactly one smooth ancestor on `CT(q, s)` with `1 ≤ q ≤ p`, obtained by
smoothing path vertices with `d`-label one until the path `r`-labels are
strictly increasing.

## References

* Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith,
  *Arithmetical Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82,
  Lemma 3.8.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Ancestors of labelings of coconut trees.** Let $x$ be a pair of vertex labelings $(d, r)$
of the coconut tree $CT(p, s)$ and $y$ a pair of vertex labelings of $CT(q, t)$. Then $y$ is an
ancestor of $x$, and $x$ a descendant of $y$, when $y$ is obtained from $x$ by a finite,
possibly empty, sequence of smoothings, each performed at a vertex where the current
$d$-label equals $1$: either at a path vertex other than the central vertex, or at a leaf.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 3.7
(ancestors and descendants; arXiv numbering). -/
public inductive CoconutAncestor : (p s : ℕ) → (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ) →
    (q t : ℕ) → (Fin q ⊕ Fin t → ℕ) × (Fin q ⊕ Fin t → ℕ) → Prop
  | refl {p s : ℕ} (x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)) : CoconutAncestor p s x p s x
  | smoothPath {p s q t : ℕ} (x : (Fin (p + 1) ⊕ Fin s → ℕ) × (Fin (p + 1) ⊕ Fin s → ℕ))
      (y : (Fin q ⊕ Fin t → ℕ) × (Fin q ⊕ Fin t → ℕ)) (i : Fin (p + 1)) (hi : i.val < p)
      (hd : x.1 (.inl i) = 1) (h : CoconutAncestor p s (coconutSmoothPath i x) q t y) :
      CoconutAncestor (p + 1) s x q t y
  | smoothLeaf {p s q t : ℕ} (x : (Fin p ⊕ Fin (s + 1) → ℕ) × (Fin p ⊕ Fin (s + 1) → ℕ))
      (y : (Fin q ⊕ Fin t → ℕ) × (Fin q ⊕ Fin t → ℕ)) (l : Fin (s + 1))
      (hd : x.1 (.inr l) = 1) (h : CoconutAncestor p s (coconutSmoothLeaf l x) q t y) :
      CoconutAncestor p (s + 1) x q t y

end

namespace CoconutAncestor

private theorem le {p s q t : ℕ}
    {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)}
    {y : (Fin q ⊕ Fin t → ℕ) × (Fin q ⊕ Fin t → ℕ)}
    (h : CoconutAncestor p s x q t y) : q ≤ p ∧ t ≤ s := by
  induction h with
  | refl _ => exact ⟨le_rfl, le_rfl⟩
  | smoothPath _ _ _ _ _ _ ih =>
      exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
  | smoothLeaf _ _ _ _ _ ih =>
      exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩

end CoconutAncestor

namespace IsArithmeticalStructure

private theorem no_zero_path {s : ℕ} (hs : 1 ≤ s)
    {d r : Fin 0 ⊕ Fin s → ℕ} (h : IsArithmeticalStructure (coconutTree 0 s) d r) : False := by
  let j0 : Fin s := ⟨0, hs⟩
  have hempty : {w | (coconutTree 0 s).Adj (.inr j0) w} = ∅ := by
    ext (i | i)
    · exact Fin.elim0 i
    · simp [coconutTree_not_adj_inr_inr]
  have heq := h.2.2.1 (.inr j0)
  rw [hempty, finsum_mem_empty] at heq
  have hpos : 0 < d (.inr j0) * r (.inr j0) := Nat.mul_pos (h.1 _) (h.2.1 _)
  omega

private theorem pos_of_arith {p s : ℕ} (hs : 1 ≤ s)
    {d r : Fin p ⊕ Fin s → ℕ} (h : IsArithmeticalStructure (coconutTree p s) d r) :
    0 < p := by
  by_contra hp
  have hp0 : p = 0 := by omega
  subst hp0
  exact no_zero_path hs h

private theorem first_eq {p s : ℕ} (hp : 1 ≤ p)
    {d r : Fin (p + 1) ⊕ Fin s → ℕ} (h : IsArithmeticalStructure (coconutTree (p + 1) s) d r)
    {i : Fin (p + 1)} (hi : i.val = 0) :
    d (.inl i) * r (.inl i) = r (.inl ⟨1, by omega⟩) := by
  have hset : {w | (coconutTree (p + 1) s).Adj (.inl i) w} = {Sum.inl ⟨1, by omega⟩} := by
    ext (j | j)
    · rw [Set.mem_ofPred_eq, coconutTree_adj_inl_inl, Set.mem_singleton_iff]
      constructor
      · rintro (hh | hh)
        · have hjval : j.val = 1 := by omega
          exact congrArg Sum.inl (Fin.ext (by simpa using hjval))
        · have hfalse : False := by omega
          exact False.elim hfalse
      · intro hj
        have hval : j.val = 1 := Fin.ext_iff.mp (Sum.inl.inj hj)
        left
        omega
    · have hne : i.val ≠ p := by omega
      rw [Set.mem_ofPred_eq, coconutTree_adj_inl_inr]
      simp [Set.mem_singleton_iff, hne]
  rw [h.2.2.1 (.inl i), hset, finsum_mem_singleton]

private theorem interior_eq {p s : ℕ}
    {d r : Fin (p + 1) ⊕ Fin s → ℕ} (h : IsArithmeticalStructure (coconutTree (p + 1) s) d r)
    {i : Fin (p + 1)} (hi0 : 0 < i.val) (hi : i.val < p) :
    d (.inl i) * r (.inl i)
      = r (.inl ⟨i.val - 1, by omega⟩) + r (.inl ⟨i.val + 1, by omega⟩) := by
  have hne : (Sum.inl ⟨i.val - 1, by omega⟩ : Fin (p + 1) ⊕ Fin s)
      ≠ Sum.inl ⟨i.val + 1, by omega⟩ := by
    intro hh
    have hval := Fin.ext_iff.mp (Sum.inl.inj hh)
    simp only at hval
    omega
  have hset : {w | (coconutTree (p + 1) s).Adj (.inl i) w}
      = {Sum.inl ⟨i.val - 1, by omega⟩} ∪ {Sum.inl ⟨i.val + 1, by omega⟩} := by
    ext (j | j)
    · rw [Set.mem_ofPred_eq, coconutTree_adj_inl_inl, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro (hh | hh)
        · right
          have hjval : j.val = i.val + 1 := by omega
          exact congrArg Sum.inl (Fin.ext (by simpa using hjval))
        · left
          have hjval : j.val = i.val - 1 := by omega
          exact congrArg Sum.inl (Fin.ext (by simpa using hjval))
      · rintro (hj | hj)
        · have hval : j.val = i.val - 1 := by simpa using Fin.ext_iff.mp (Sum.inl.inj hj)
          right
          omega
        · have hval : j.val = i.val + 1 := by simpa using Fin.ext_iff.mp (Sum.inl.inj hj)
          left
          omega
    · have hleaf : i.val ≠ p := by omega
      rw [Set.mem_ofPred_eq, coconutTree_adj_inl_inr]
      simp [Set.mem_singleton_iff, hleaf]
  have hdisj : Disjoint
      ({Sum.inl ⟨i.val - 1, by omega⟩} : Set (Fin (p + 1) ⊕ Fin s))
      ({Sum.inl ⟨i.val + 1, by omega⟩} : Set (Fin (p + 1) ⊕ Fin s)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_singleton_iff] at hx hy
    subst hx
    exact hne hy
  rw [h.2.2.1 (.inl i), hset, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _),
    finsum_mem_singleton, finsum_mem_singleton]

private theorem exists_le_of_smooth {p s : ℕ}
    {x : (Fin (p + 1) ⊕ Fin s → ℕ) × (Fin (p + 1) ⊕ Fin s → ℕ)}
    (hx : IsArithmeticalStructure (coconutTree (p + 1) s) x.1 x.2) {i : Fin (p + 1)}
    (hi : i.val < p) (hd : x.1 (.inl i) = 1) :
    ∃ k : Fin (p + 1), i.val < k.val ∧ x.2 (.inl k) ≤ x.2 (.inl i) := by
  have hp : 1 ≤ p := by omega
  by_cases hi0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, by change i.val < 1; omega, ?_⟩
    have heq := first_eq hp hx hi0
    rw [hd, one_mul] at heq
    omega
  · have hi0pos : 0 < i.val := Nat.pos_of_ne_zero hi0
    refine ⟨⟨i.val + 1, by omega⟩, by change i.val < i.val + 1; omega, ?_⟩
    have heq := interior_eq hx hi0pos hi
    rw [hd, one_mul] at heq
    omega

end IsArithmeticalStructure

namespace CoconutAncestor

private theorem embedding_of_ancestor {p s q tm : ℕ}
    {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)}
    {y : (Fin q ⊕ Fin tm → ℕ) × (Fin q ⊕ Fin tm → ℕ)}
    (h : CoconutAncestor p s x q tm y) : (ht : tm = s) →
    IsArithmeticalStructure (coconutTree p s) x.1 x.2 → 1 ≤ s →
      ∃ f : Fin q → Fin p, StrictMono f ∧ (∀ j, y.2 (.inl j) = x.2 (.inl (f j))) ∧
        (∀ l : Fin tm, y.2 (.inr l) = x.2 (.inr (Fin.cast ht l))) ∧
        (∀ m, (∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)) → ∃ j, f j = m) := by
  induction h with
  | refl _ =>
      intro ht _ _
      refine ⟨id, strictMono_id, fun j => rfl, ?_, fun m _ => ⟨m, rfl⟩⟩
      intro l
      have heq : Fin.cast ht l = l := Fin.ext (Fin.val_cast ht l)
      rw [heq]
  | smoothPath x y i hi hd h1 ih =>
      intro ht hx hs
      have hxmid := IsArithmeticalStructure.coconutSmoothPath hs hx i hi hd
      obtain ⟨f1, hf1mono, hf1path, hf1leaf, hf1min⟩ := ih ht hxmid hs
      refine ⟨fun j => i.succAbove (f1 j), (Fin.strictMono_succAbove i).comp hf1mono,
        fun j => hf1path j, fun l => hf1leaf l, ?_⟩
      intro m hm
      have hne : m ≠ i := by
        intro hcontra
        subst hcontra
        obtain ⟨k, hlt, hle⟩ := IsArithmeticalStructure.exists_le_of_smooth hx hi hd
        have hlt' := hm k hlt
        omega
      obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hne
      have hj0min : ∀ k, j0.val < k.val → (coconutSmoothPath i x).2 (.inl j0)
          < (coconutSmoothPath i x).2 (.inl k) := by
        intro k hk
        have hlt1 : j0 < k := Fin.lt_def.mpr hk
        have hsucc := (Fin.strictMono_succAbove i) hlt1
        have hval := Fin.lt_def.mp hsucc
        rw [hj0] at hval
        change x.2 (.inl (i.succAbove j0)) < x.2 (.inl (i.succAbove k))
        rw [hj0]
        exact hm _ hval
      obtain ⟨j, hj⟩ := hf1min j0 hj0min
      exact ⟨j, by simp only [hj, hj0]⟩
  | smoothLeaf x y l hd h1 ih =>
      intro ht _ _
      have hle := (le h1).2
      omega

end CoconutAncestor

namespace RightMin

private theorem exists_min_of_not_min {p : ℕ} (a : Fin p → ℕ) {i : Fin p}
    (h : ∃ k, i.val < k.val ∧ a k ≤ a i) :
    ∃ m, i.val < m.val ∧ a m ≤ a i ∧ ∀ l, m.val < l.val → a m < a l := by
  classical
  let S : Finset (Fin p) := Finset.univ.filter (fun k => i.val < k.val ∧ a k ≤ a i)
  have hSnonempty : S.Nonempty := by
    obtain ⟨k0, hk0lt, hk0le⟩ := h
    exact ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ k0, hk0lt, hk0le⟩⟩
  obtain ⟨m0, hm0S, hmin⟩ := Finset.exists_min_image S a hSnonempty
  have hm0mem : i.val < m0.val ∧ a m0 ≤ a i := (Finset.mem_filter.mp hm0S).2
  let T : Finset (Fin p) := S.filter (fun k => a k = a m0)
  have hTnonempty : T.Nonempty := by
    refine ⟨m0, Finset.mem_filter.mpr ⟨hm0S, rfl⟩⟩
  obtain ⟨m, hmT, hmax⟩ := Finset.exists_max_image T (fun k => k.val) hTnonempty
  have hmS : m ∈ S := (Finset.mem_filter.mp hmT).1
  have hmeq : a m = a m0 := (Finset.mem_filter.mp hmT).2
  have hmmem : i.val < m.val ∧ a m ≤ a i := (Finset.mem_filter.mp hmS).2
  refine ⟨m, hmmem.1, hmmem.2, ?_⟩
  intro l hl
  by_contra hcon
  have hle : a l ≤ a m := le_of_not_gt hcon
  have hlS : l ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_, ?_⟩
    · omega
    · omega
  have hminle : a m0 ≤ a l := hmin l hlS
  have hleq : a l = a m0 := by omega
  have hlT : l ∈ T := Finset.mem_filter.mpr ⟨hlS, by omega⟩
  have hmaxle : l.val ≤ m.val := hmax l hlT
  omega

private theorem eq_of_strictMono_range_eq {q : ℕ} {f g : Fin q → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : Set.range f = Set.range g) : f = g := by
  classical
  by_contra hne
  have hex : ∃ i, f i ≠ g i := Function.ne_iff.mp hne
  let P : ℕ → Prop := fun n => ∃ i : Fin q, i.val = n ∧ f i ≠ g i
  have hPdec : DecidablePred P := fun n => Fintype.decidableExistsFintype
  have hPex : ∃ n, P n := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i.val, i, rfl, hi⟩
  let n0 := Nat.find hPex
  have hn0spec := Nat.find_spec hPex
  have hn0min : ∀ m, m < n0 → ¬ P m := by
    intro m hm hPm
    have hle := Nat.find_min' hPex hPm
    omega
  obtain ⟨i0, hi0val, hi0ne⟩ := hn0spec
  have hagree : ∀ j : Fin q, j.val < n0 → f j = g j := by
    intro j hj
    by_contra hjne
    exact hn0min j.val hj ⟨j, rfl, hjne⟩
  rcases lt_or_gt_of_ne hi0ne with hlt | hgt
  · have hmem : f i0 ∈ Set.range g := hrange ▸ Set.mem_range_self i0
    obtain ⟨j, hj⟩ := Set.mem_range.mp hmem
    have hgjlt : g j < g i0 := by omega
    have hji : j < i0 := by
      by_contra hcon
      have hle : i0 ≤ j := le_of_not_gt hcon
      have hmon := hg.monotone hle
      omega
    have hjval : j.val < n0 := by
      have := Fin.lt_def.mp hji
      omega
    have heq := hagree j hjval
    have hfjlt : f j < f i0 := hf hji
    omega
  · have hmem : g i0 ∈ Set.range f := hrange.symm ▸ Set.mem_range_self i0
    obtain ⟨j, hj⟩ := Set.mem_range.mp hmem
    have hfjlt : f j < f i0 := by omega
    have hji : j < i0 := by
      by_contra hcon
      have hle : i0 ≤ j := le_of_not_gt hcon
      have hmon := hf.monotone hle
      omega
    have hjval : j.val < n0 := by
      have := Fin.lt_def.mp hji
      omega
    have heq := hagree j hjval
    have hgjlt : g j < g i0 := hg hji
    omega

private theorem range_eq_minima {p s q : ℕ}
    {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)}
    {y : (Fin q ⊕ Fin s → ℕ) × (Fin q ⊕ Fin s → ℕ)} {f : Fin q → Fin p}
    (hfmono : StrictMono f) (hfpath : ∀ j, y.2 (.inl j) = x.2 (.inl (f j)))
    (hfmin : ∀ m, (∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)) → ∃ j, f j = m)
    (hmono : StrictMono (fun j : Fin q => y.2 (.inl j))) :
    Set.range f = {m | ∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)} := by
  ext m
  constructor
  · rintro ⟨j, rfl⟩
    by_contra hcon
    simp only [Set.mem_ofPred_eq] at hcon
    push Not at hcon
    obtain ⟨k, hklt, hkle⟩ := hcon
    obtain ⟨m2, hm2lt, hm2le, hm2min⟩ := exists_min_of_not_min (fun t => x.2 (.inl t))
      ⟨k, hklt, hkle⟩
    obtain ⟨j2, hj2⟩ := hfmin m2 hm2min
    have hflt : f j < f j2 := by
      have hval : (f j).val < (f j2).val := by
        rw [hj2]
        exact hm2lt
      exact Fin.lt_def.mpr hval
    have hjlt : j < j2 := by
      by_contra hcon2
      have hle2 : j2 ≤ j := le_of_not_gt hcon2
      have hmon := hfmono.monotone hle2
      exact absurd hmon (not_le_of_gt hflt)
    have hrlt : y.2 (.inl j) < y.2 (.inl j2) := hmono hjlt
    rw [hfpath j, hfpath j2, hj2] at hrlt
    omega
  · intro hm
    obtain ⟨j, hj⟩ := hfmin m hm
    exact ⟨j, hj⟩

end RightMin

namespace IsArithmeticalStructure

private theorem exists_smooth_ancestor (s : ℕ) (hs : 1 ≤ s) :
    ∀ p (x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)),
      IsArithmeticalStructure (coconutTree p s) x.1 x.2 → (∀ j, 2 ≤ x.1 (.inr j)) →
      ∃ y : Σ q : ℕ, (Fin q ⊕ Fin s → ℕ) × (Fin q ⊕ Fin s → ℕ),
        1 ≤ y.1 ∧ y.1 ≤ p ∧ IsSmoothCoconut y.1 s y.2.1 y.2.2 ∧
        CoconutAncestor p s x y.1 s y.2 := by
  intro p
  induction p with
  | zero =>
      intro x hx _
      exact absurd hx (by simpa using no_zero_path hs (d := x.1) (r := x.2))
  | succ n ih =>
      intro x hx hleaf
      by_cases hsm : ∀ i : Fin (n + 1), i.val + 1 < n + 1 → 2 ≤ x.1 (.inl i)
      · refine ⟨⟨n + 1, x⟩, by change 1 ≤ n + 1; omega, le_rfl, ⟨hx, hsm, hleaf⟩,
          CoconutAncestor.refl x⟩
      · push Not at hsm
        obtain ⟨i, hi, hd2⟩ := hsm
        have hdpos := hx.1 (.inl i)
        have hd : x.1 (.inl i) = 1 := by omega
        have hi' : i.val < n := by omega
        have hxmid := coconutSmoothPath hs hx i hi' hd
        have hleafmid : ∀ j, 2 ≤ (_root_.MetaMathlibExt.coconutSmoothPath i x).1 (.inr j) :=
          fun j => hleaf j
        obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih (_root_.MetaMathlibExt.coconutSmoothPath i x)
          hxmid hleafmid
        exact ⟨y, hy1, Nat.le_succ_of_le hy2, hy3,
          CoconutAncestor.smoothPath x y.2 i hi' hd hy4⟩

end IsArithmeticalStructure

/-- **Unique smooth ancestor.** Let $s \ge 1$ and let $(d, r)$ be an arithmetical structure on the
coconut tree $CT(p, s)$ with $d(\ell_j) \ge 2$ at every leaf $\ell_j$. Then there is exactly one
pair consisting of a number $q$ with $1 \le q \le p$ and a smooth arithmetical structure on
$CT(q, s)$ that is a coconut ancestor of $(d, r)$, that is, one obtained from $(d, r)$ by a
possibly empty sequence of smoothings, each performed at a vertex whose current $d$-label is $1$
and which is either a leaf or a path vertex other than the last path vertex (the one adjacent to
the leaves).

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Lemma 3.8
(`integers-2025-A82-lem-4`). -/
public theorem IsArithmeticalStructure.existsUnique_smooth_coconutAncestor {p s : ℕ}
    (hs : 1 ≤ s) {x : (Fin p ⊕ Fin s → ℕ) × (Fin p ⊕ Fin s → ℕ)}
    (hx : IsArithmeticalStructure (coconutTree p s) x.1 x.2) (hleaf : ∀ j, 2 ≤ x.1 (.inr j)) :
    ∃! y : Σ q : ℕ, (Fin q ⊕ Fin s → ℕ) × (Fin q ⊕ Fin s → ℕ),
      1 ≤ y.1 ∧ y.1 ≤ p ∧ IsSmoothCoconut y.1 s y.2.1 y.2.2 ∧ CoconutAncestor p s x y.1 s y.2 := by
  obtain ⟨y0, hy0⟩ := IsArithmeticalStructure.exists_smooth_ancestor s hs p x hx hleaf
  refine ⟨y0, hy0, fun y1 hy1 => ?_⟩
  obtain ⟨q0, z0⟩ := y0
  obtain ⟨q1, z1⟩ := y1
  obtain ⟨h10, h20, h30, h40⟩ := hy0
  obtain ⟨h11, h21, h31, h41⟩ := hy1
  dsimp only at h10 h20 h30 h40 h11 h21 h31 h41
  have h10' : 1 ≤ q0 := h10
  have h11' : 1 ≤ q1 := h11
  have hq0pos : 0 < q0 := by omega
  have hq1pos : 0 < q1 := by omega
  have hmono0 : StrictMono (fun j : Fin q0 => z0.2 (.inl j)) :=
    ((IsArithmeticalStructure.isSmoothCoconut_iff hq0pos h30.1).mp h30).2
  have hmono1 : StrictMono (fun j : Fin q1 => z1.2 (.inl j)) :=
    ((IsArithmeticalStructure.isSmoothCoconut_iff hq1pos h31.1).mp h31).2
  obtain ⟨f0, hf0mono, hf0path, hf0leaf, hf0min⟩ :=
    CoconutAncestor.embedding_of_ancestor h40 rfl hx hs
  obtain ⟨f1, hf1mono, hf1path, hf1leaf, hf1min⟩ :=
    CoconutAncestor.embedding_of_ancestor h41 rfl hx hs
  have hrange0 := RightMin.range_eq_minima hf0mono hf0path hf0min hmono0
  have hrange1 := RightMin.range_eq_minima hf1mono hf1path hf1min hmono1
  have hrangeeq : Set.range f0 = Set.range f1 := by rw [hrange0, hrange1]
  have hcard0 : (Set.range f0).ncard = q0 := by
    rw [Set.ncard_range_of_injective hf0mono.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hcard1 : (Set.range f1).ncard = q1 := by
    rw [Set.ncard_range_of_injective hf1mono.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hqeq : q0 = q1 := by
    have := congrArg Set.ncard hrangeeq
    omega
  subst hqeq
  have hpathrange : Set.range (fun j : Fin q0 => z0.2 (.inl j))
      = Set.range (fun j : Fin q0 => z1.2 (.inl j)) := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      have hmM : f0 j ∈ {m | ∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)} := by
        rw [←hrange0]
        exact Set.mem_range_self j
      have hmem1 : f0 j ∈ Set.range f1 := by
        rw [hrange1]
        exact hmM
      obtain ⟨j1, hj1⟩ := hmem1
      refine ⟨j1, ?_⟩
      dsimp only
      rw [hf1path j1, hf0path j, hj1]
    · rintro ⟨j, rfl⟩
      have hmM : f1 j ∈ {m | ∀ k, m.val < k.val → x.2 (.inl m) < x.2 (.inl k)} := by
        rw [←hrange1]
        exact Set.mem_range_self j
      have hmem0 : f1 j ∈ Set.range f0 := by
        rw [hrange0]
        exact hmM
      obtain ⟨j0, hj0⟩ := hmem0
      refine ⟨j0, ?_⟩
      dsimp only
      rw [hf0path j0, hf1path j, hj0]
  have hpathfun : (fun j : Fin q0 => z0.2 (.inl j)) = fun j : Fin q0 => z1.2 (.inl j) :=
    RightMin.eq_of_strictMono_range_eq hmono0 hmono1 hpathrange
  have hrpath : ∀ j : Fin q0, z0.2 (.inl j) = z1.2 (.inl j) := fun j => congrFun hpathfun j
  have hrleaf : ∀ l : Fin s, z0.2 (.inr l) = z1.2 (.inr l) := by
    intro l
    have h0 := hf0leaf (Fin.cast rfl l)
    have h1 := hf1leaf (Fin.cast rfl l)
    simpa using h0.trans h1.symm
  have hr : z0.2 = z1.2 := by
    funext v
    cases v with
    | inl j => exact hrpath j
    | inr l => exact hrleaf l
  have hd : z0.1 = z1.1 := by
    funext v
    have heq0 := h30.1.2.2.1 v
    have heq1 := h31.1.2.2.1 v
    rw [hr] at heq0
    have hpos := h30.1.2.1 v
    rw [hr] at hpos
    have hsum : (∑ᶠ w ∈ {w | (coconutTree q0 s).Adj v w}, z1.2 w)
        = ∑ᶠ w ∈ {w | (coconutTree q0 s).Adj v w}, z1.2 w := rfl
    have hmul : z0.1 v * z1.2 v = z1.1 v * z1.2 v := by
      rw [heq0, heq1]
    exact Nat.mul_right_cancel hpos hmul
  have hz : z0 = z1 := Prod.ext hd hr
  subst hz
  rfl

end MetaMathlibExt
