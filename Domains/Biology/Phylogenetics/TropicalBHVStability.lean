/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Geometry.Metric.TropicalProjectiveDistance
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tropical stability for rooted phylogenetic trees

The coordinate of an edge is indexed by the clade below it. Singletons are pendant edges;
the full leaf set has no edge above it. Complementary clades at the root are separate
coordinates, even though they make the same cut in the unrooted tree. Nonnegative lengths
allow a point on a common face to be represented in either incident orthant.
-/

@[expose] public section

namespace Phylogenetics.Tropical

open Finset
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Cslib.Bioinformatics.Phylogenetics.Splits (exists_isBinaryHierarchy_superset)

/-- A rooted metric tree on `n` labeled leaves assigns nonnegative lengths to clades in
some binary hierarchy on the full leaf set. Clades outside that hierarchy have length zero,
as does the full leaf set. A singleton indexes an external edge, including next to the root.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §§2.1–2.2;
Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §§2–3. -/
structure Tree (n : ℕ) where
  /-- The length of the edge subtending each clade, zero when absent. -/
  length : Finset (Fin n) → ℝ
  /-- All branch lengths are nonnegative. -/
  nonneg : ∀ C, 0 ≤ length C
  /-- There is no edge above the root. -/
  root_zero : length univ = 0
  /-- The nonzero coordinates lie in a common rooted binary hierarchy. -/
  supported : ∃ H, IsBinaryHierarchy univ H ∧ ∀ C ∉ H, length C = 0

variable {n : ℕ}

/-- Two rooted trees on the same `n` leaves are in a common closed BHV orthant when both
length functions vanish outside a single binary hierarchy.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §§2, 4;
Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §2.2. -/
def CommonOrthant (x y : Tree n) : Prop :=
  ∃ H, IsBinaryHierarchy univ H ∧ ∀ C ∉ H, x.length C = 0 ∧ y.length C = 0

/-- The Euclidean cost of a segment between rooted tree coordinates is the square root
of the sum of squared clade-length differences, including singleton (external) coordinates.
It measures the straight BHV segment when the trees share a closed orthant.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, proof of Theorem 11, p. 9. -/
noncomputable def euclideanCost (x y : Tree n) : ℝ :=
  √(∑ C, (x.length C - y.length C) ^ 2)

/-- A polygonal path from `x` to `y` of length `L` consists of a finite sequence of
segments in closed BHV orthants, with the costs of those segments summing to `L`.
The empty path at `x` has cost zero.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §4;
Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, proof of Theorem 11. -/
inductive OrthantPath (x : Tree n) : Tree n → ℝ → Prop where
  /-- The constant path. -/
  | nil : OrthantPath x x 0
  /-- Append one straight segment within a common closed orthant. -/
  | snoc {y z L} : OrthantPath x y L → CommonOrthant y z →
      OrthantPath x z (L + euclideanCost y z)

/-- Extended BHV distance on rooted trees with `n` labeled leaves is the infimum of the
lengths of finite paths whose successive endpoints share a closed orthant. Each segment
is Euclidean in all of its coordinates, including the pendant lengths.

Sources: Billera, Holmes and Vogtmann, *Geometry of the space of phylogenetic trees*, §4;
Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §3.1, after Theorem 11. -/
noncomputable def bhvDistance (x y : Tree n) : ℝ := sInf {L | OrthantPath x y L}

private theorem path_exists (x y : Tree n) : ∃ L, OrthantPath x y L := by
  obtain ⟨H, hh, hx⟩ := x.supported
  obtain ⟨K, hk, hy⟩ := y.supported
  let o : Tree n := ⟨fun _ => 0, fun _ => le_rfl, rfl, H, hh, fun _ _ => rfl⟩
  have hxo : CommonOrthant x o := ⟨H, hh, fun C hC => ⟨hx C hC, rfl⟩⟩
  have hoy : CommonOrthant o y := ⟨K, hk, fun C hC => ⟨rfl, hy C hC⟩⟩
  exact ⟨_, ((OrthantPath.nil (x := x)).snoc hxo).snoc hoy⟩

private theorem path_nonneg {x y : Tree n} {L : ℝ} (h : OrthantPath x y L) : 0 ≤ L := by
  induction h with
  | nil => exact le_rfl
  | snoc _ _ ih => exact add_nonneg ih (Real.sqrt_nonneg _)

private theorem bhv_le_cost {x y : Tree n} (h : CommonOrthant x y) :
    bhvDistance x y ≤ euclideanCost x y := by
  apply csInf_le ⟨0, fun _ hL => path_nonneg hL⟩
  simpa only [zero_add] using (OrthantPath.nil (x := x)).snoc h

/-- For distinct leaves comprising the pair `p`, their distance is the sum of the lengths
of clades containing exactly one member of `p`, namely the edges on the path joining them.
The same formula is used for arbitrary finite `p` without a path interpretation.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, §2.1, equation (3). -/
noncomputable def leafDistance (x : Tree n) (p : Finset (Fin n)) : ℝ :=
  ∑ C ∈ univ.filter (fun C : Finset (Fin n) => (C ∩ p).card = 1), x.length C

/-- The tropical distance between trees on `n ≥ 2` leaves is the maximum minus the minimum
of the leaf-distance differences over all unordered pairs of distinct leaves.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, equation (3) and Definitions 7, 9. -/
noncomputable def tropicalDistance (hn : 2 ≤ n) (x y : Tree n) : ℝ :=
  TropicalProjective.distance (univ.powersetCard 2)
    (powersetCard_nonempty.mpr (by simpa using hn)) (leafDistance x) (leafDistance y)

private def rows (H : Finset (Finset (Fin n))) (P : Finset (Fin n)) :=
  H.filter fun C => (C ∩ P).card = 1

private def active (H : Finset (Finset (Fin n))) (p q : Finset (Fin n)) :=
  (rows H p \ rows H q) ∪ (rows H q \ rows H p)

private noncomputable def truncatedDistance (keep : Finset (Fin n) → Bool) (x : Tree n) (p : Finset (Fin n)) :=
  ∑ C ∈ (univ.filter fun C => keep C = true ∧ (C ∩ p).card = 1), x.length C

private theorem sum_on_chart (keep : Finset (Fin n) → Bool) (x : Tree n)
    (H : Finset (Finset (Fin n))) (hx : ∀ C ∉ H, x.length C = 0) (p : Finset (Fin n)) :
    truncatedDistance keep x p = ∑ C ∈ rows (H.filter fun C => keep C) p, x.length C := by
  symm
  apply sum_subset
  · intro C hC
    simp only [rows, mem_filter, mem_univ, true_and] at hC ⊢
    exact ⟨hC.1.2, hC.2⟩
  · intro C hC hnot
    apply hx C
    intro hm
    exact hnot (by simpa [rows, hm] using hC)

private theorem contrast_local (keep : Finset (Fin n) → Bool) (x y : Tree n)
    (H : Finset (Finset (Fin n))) (hout : ∀ C ∉ H, x.length C = 0 ∧ y.length C = 0)
    (p q : Finset (Fin n)) :
    (truncatedDistance keep x p - truncatedDistance keep y p) -
      (truncatedDistance keep x q - truncatedDistance keep y q) ≤
      √((active (H.filter fun C => keep C) p q).card : ℝ) * euclideanCost x y := by
  simp_rw [sum_on_chart keep x H (fun C h => (hout C h).1),
    sum_on_chart keep y H (fun C h => (hout C h).2), ← sum_sub_distrib]
  exact TropicalProjective.sum_sub_sum_le _ _ _

private theorem contrast_global (keep : Finset (Fin n) → Bool) (x y : Tree n)
    (p q : Finset (Fin n)) (k : ℕ) (hk : 0 < k)
    (hcount : ∀ H, IsBinaryHierarchy univ H → (active (H.filter fun C => keep C) p q).card ≤ k) :
    (truncatedDistance keep x p - truncatedDistance keep y p) -
      (truncatedDistance keep x q - truncatedDistance keep y q) ≤ √(k : ℝ) * bhvDistance x y := by
  let f := fun z => truncatedDistance keep z p - truncatedDistance keep z q
  have hlocal {a b : Tree n} (hab : CommonOrthant a b) :
      f a - f b ≤ √(k : ℝ) * euclideanCost a b := by
    obtain ⟨H, hH, ho⟩ := hab
    have h := contrast_local keep a b H ho p q
    have hc : √((active (H.filter fun C => keep C) p q).card : ℝ) ≤ √(k : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hcount H hH)
    have hl := h.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
    dsimp [f]
    linarith
  have hpath {z L} (h : OrthantPath x z L) : f x - f z ≤ √(k : ℝ) * L := by
    induction h with
    | nil => simp
    | snoc _ hab ih => have hs := hlocal hab; rw [mul_add]; linarith
  have hpos : 0 < √(k : ℝ) := by positivity
  have hinf : (f x - f y) / √(k : ℝ) ≤ bhvDistance x y :=
    le_csInf (path_exists x y) fun L hL => (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hpath hL)
  have hh := (div_le_iff₀ hpos).1 hinf
  dsimp [f] at hh
  linarith [mul_comm (bhvDistance x y) (√(k : ℝ))]

end Phylogenetics.Tropical
