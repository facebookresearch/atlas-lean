/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Axis-parallel polygonal paths

In an open set in a finite real coordinate space, any two points joined by a continuous path
can instead be joined by finitely many axis-parallel segments in the set. In the coordinate
box spanned by the endpoints, changing each unequal coordinate once is optimal: every chain
must change each such coordinate at least once.
-/

public section

open Set Metric

namespace CoordinatePolygonalPath

variable {ι : Type*}

/-- **An axis-parallel chain of prescribed length.**
For a set $U\subseteq\mathbb R^I$, a natural number $n$ and endpoints $x,y$, this says that
$x$ and $y$ are joined by exactly $n$ nonconstant straight segments in $U$, each changing
only one coordinate. The chain with no segments is allowed at any point of $U$.

Source: proved here. -/
@[expose] def Legs (U : Set (ι → ℝ)) : ℕ → (ι → ℝ) → (ι → ℝ) → Prop
  | 0, x, y => x = y ∧ x ∈ U
  | n + 1, x, y => ∃ z, Legs U n x z ∧ z ≠ y ∧ segment ℝ z y ⊆ U ∧
      ∃ i, ∀ j ≠ i, z j = y j

private theorem append {U : Set (ι → ℝ)} {m n : ℕ} {x y z : ι → ℝ}
    (h : Legs U m x y) (k : Legs U n y z) : Legs U (m + n) x z := by
  induction n generalizing z with
  | zero => obtain ⟨rfl, -⟩ := k; exact h
  | succ n ih => obtain ⟨w, hw, hne, hs, hi⟩ := k; exact ⟨w, ih hw, hne, hs, hi⟩

variable [Fintype ι]

open Classical in
private theorem lower {U : Set (ι → ℝ)} {n : ℕ} {x y : ι → ℝ} (h : Legs U n x y) :
    (Finset.univ.filter (fun i => x i ≠ y i)).card ≤ n := by
  classical
  induction n generalizing y with
  | zero => obtain ⟨rfl, -⟩ := h; simp
  | succ n ih =>
    obtain ⟨z, hz, -, -, i, hi⟩ := h
    refine (Finset.card_le_card (t := insert i (Finset.univ.filter (fun j => x j ≠ z j))) ?_).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih hz) 1))
    intro j hj; by_cases e : j = i
    · simp [e]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_insert_of_mem (by simpa [hi j e] using hj)

open Classical in
/-- **Fewest axis-parallel segments between the endpoints of a box.**
Let $I$ be finite, $x,y\in\mathbb R^I$, and $U$ a set containing the closed coordinate box
spanned by $x$ and $y$. Among the numbers of nonconstant axis-parallel segments in chains
from $x$ to $y$ in $U$, the least is the number of coordinates at which $x$ and $y$ differ.

Source: proved here. -/
theorem least_legs {x y : ι → ℝ} {U : Set (ι → ℝ)} (hU : uIcc x y ⊆ U) :
    IsLeast {n : ℕ | Legs U n x y} (Finset.univ.filter (fun i => x i ≠ y i)).card := by
  classical
  let D := Finset.univ.filter (fun i => x i ≠ y i)
  let v (s : Finset ι) (j : ι) := if j ∈ s then y j else x j
  have hbox (s : Finset ι) : v s ∈ uIcc x y := by
    rw [← pi_univ_uIcc]; intro j _; by_cases hj : j ∈ s
    all_goals simp [v, hj]
  have build (s : Finset ι) (hs : s ⊆ D) : Legs U s.card x (v s) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by ext j; simp [v], hU left_mem_uIcc⟩
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi]
      refine ⟨v s, ih (Finset.Subset.trans (Finset.subset_insert _ _) hs), ?_, ?_, i, ?_⟩
      · have hne := (Finset.mem_filter.mp (hs (Finset.mem_insert_self _ _))).2
        intro he; apply hne; simpa [v, hi] using congrFun he i
      · exact ((convex_Icc (𝕜 := ℝ) _ _).segment_subset (hbox s) (hbox (insert i s))).trans hU
      · intro j hj; simp [v, hj]
  have hv : v D = y := by
    ext j; by_cases h : x j = y j <;> simp [v, D, h]
  refine ⟨?_, fun _ h => lower h⟩
  have HB := build D Finset.Subset.rfl
  rwa [hv] at HB

private theorem local_box {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ} (hx : x ∈ U) :
    ∃ r > 0, ∀ y ∈ ball x r, uIcc x y ⊆ U := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨r, hr, fun y hy z hz => h ?_⟩
  rw [← pi_univ_uIcc] at hz
  apply (dist_pi_lt_iff hr).mpr; intro i
  have hi := (dist_pi_lt_iff hr).mp hy i
  rw [Real.dist_eq, abs_sub_lt_iff] at hi ⊢
  rcases mem_uIcc.mp (hz i trivial) with h | h <;> constructor <;> linarith [h.1, h.2]

omit [Fintype ι] in
/-- **Continuous and axis-parallel polygonal paths have the same reach in an open set.**
Let $U$ be an open subset of a finite real coordinate space, and let $x,y$ be two points.
There is a continuous path from $x$ to $y$ in $U$ if and only if a finite chain of nonconstant
axis-parallel segments in $U$ joins them, including a zero-segment chain when $x=y\in U$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.3, Exercise
9.3.9, p. 89, asks for piecewise smooth paths in a path-connected open set. The restriction
to axis-parallel segments and the pointwise path-component formulation are derived here. -/
theorem joinedIn_iff [Finite ι] {U : Set (ι → ℝ)} (hU : IsOpen U) (x y : ι → ℝ) :
    JoinedIn U x y ↔ ∃ n, Legs U n x y := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro h; let R := {z | ∃ n, Legs U n x z}
    have connect {v w : ι → ℝ} (h : v ∈ R) (hb : uIcc v w ⊆ U) : w ∈ R := by
      obtain ⟨n, hn⟩ := h
      exact ⟨_, append hn (least_legs hb).1⟩
    have hR : R ⊆ U := by
      rintro z ⟨n, hn⟩; cases n with
      | zero => obtain ⟨rfl, hx⟩ := hn; exact hx
      | succ n => obtain ⟨w, -, -, hseg, -⟩ := hn; exact hseg (right_mem_segment ..)
    have hRO : IsOpen R := Metric.isOpen_iff.mpr fun z hz => by
      obtain ⟨r, hr, hb⟩ := local_box hU (hR hz)
      exact ⟨r, hr, fun w hw => connect hz (hb w hw)⟩
    have hDO : IsOpen (U \ R) := Metric.isOpen_iff.mpr fun z hz => by
      obtain ⟨r, hr, hb⟩ := local_box hU hz.1
      refine ⟨r, hr, fun w hw => ⟨hb w hw right_mem_uIcc, fun hwr => hz.2 (connect hwr ?_)⟩⟩
      simpa only [uIcc_comm w z] using hb w hw
    have hx : x ∈ R := ⟨0, rfl, h.mem.1⟩
    obtain ⟨γ, hγ⟩ := h
    have hrange : range γ ⊆ R ∪ (U \ R) := by
      rw [union_sdiff_cancel hR]; exact range_subset_iff.mpr hγ
    exact (isPreconnected_range γ.continuous).subset_left_of_subset_union hRO hDO
      disjoint_sdiff_right hrange ⟨x, γ.source_mem_range, hx⟩ γ.target_mem_range
  · rintro ⟨n, hn⟩; induction n generalizing y with
    | zero => obtain ⟨rfl, hx⟩ := hn; exact JoinedIn.refl hx
    | succ n ih =>
      obtain ⟨z, hz, -, hs, -⟩ := hn
      have a := left_mem_segment ℝ z y; have b := right_mem_segment ℝ z y
      have hpath := (convex_segment (𝕜 := ℝ) z y).isPathConnected ⟨z, a⟩
      exact (ih z hz).trans ((hpath.joinedIn z a y b).mono hs)

omit [Fintype ι] in
/-- **Realizing an axis-parallel chain by regular affine pieces.**
Let $U\subseteq\mathbb R^I$, and suppose $x,y$ are joined by $n$ nonconstant axis-parallel
segments in $U$. There is a continuous map $g:\mathbb R\to\mathbb R^I$ with $g(0)=x$ and
$g(n)=y$ mapping $[0,n]$ into $U$. On each interval $[k,k+1]$ for $0\le k<n$, it has the
form $g(t)=g(k)+(t-k)v$ with a nonzero vector $v$ supported on one coordinate.

Source: proved here. -/
theorem Legs.parametrize {U : Set (ι → ℝ)} {x y : ι → ℝ} {n : ℕ} (h : Legs U n x y) :
    ∃ g : ℝ → (ι → ℝ), Continuous g ∧ g 0 = x ∧ g n = y ∧ MapsTo g (Icc 0 n) U ∧
      ∀ k : ℕ, k < n → ∃ v : ι → ℝ, v ≠ 0 ∧ (∃ i, ∀ j ≠ i, v j = 0) ∧
        ∀ t ∈ Icc (k : ℝ) (k + 1), g t = g k + (t - k) • v := by
  induction n generalizing y with
  | zero =>
    obtain ⟨rfl, hx⟩ := h
    exact ⟨fun _ => x, continuous_const, rfl, rfl, fun _ _ => hx, fun k hk => by omega⟩
  | succ n ih =>
    obtain ⟨z, hz, hne, hs, i, hi⟩ := h
    obtain ⟨g, hg, h0, hend, him, hleg⟩ := ih hz
    let line (t : ℝ) := z + (t - n) • (y - z)
    have heq : g n = line n := by simp [line, hend]
    let G (t : ℝ) := if t ≤ n then g t else line t
    have hc : Continuous G := hg.if_le (by dsimp [line]; fun_prop) continuous_id continuous_const
      (fun t (ht : t = n) => ht ▸ heq)
    have hG {t : ℝ} (ht : t ≤ n) : G t = g t := by simp [G, ht]
    have hline {t : ℝ} (ht : n ≤ t) : G t = line t := by
      rcases ht.eq_or_lt with h | h
      · subst t; exact (hG le_rfl).trans heq
      · simp [G, h.not_ge]
    refine ⟨G, hc, (hG (Nat.cast_nonneg _)).trans h0, ?_, ?_, ?_⟩
    · rw [Nat.cast_succ, hline (by linarith)]; simp [line]
    · intro t ht; by_cases hn : t ≤ n
      · rw [hG hn]; exact him ⟨ht.1, hn⟩
      · rw [hline (le_of_not_ge hn)]; apply hs
        apply (convex_segment (𝕜 := ℝ) z y).add_smul_sub_mem (left_mem_segment ..)
          (right_mem_segment ..)
        have ht' := ht.2; rw [Nat.cast_succ] at ht'; exact ⟨by linarith, by linarith⟩
    · intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · obtain ⟨v, hv, hv', hpiece⟩ := hleg k hk
        have hb : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        exact ⟨v, hv, hv', fun t ht => by
          rw [hG (ht.2.trans hb), hG (by linarith : (k : ℝ) ≤ n)]; exact hpiece t ht⟩
      · refine ⟨y - z, sub_ne_zero.mpr hne.symm,
          ⟨i, fun j hj => sub_eq_zero.mpr (hi j hj).symm⟩, ?_⟩
        intro t ht; rw [hline ht.1, hG le_rfl, hend]

end CoordinatePolygonalPath
