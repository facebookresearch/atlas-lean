/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffPass
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Classical Grundy-one positions and Wythoff's game with a pass

If at least one pile has size at least nine, a position with the pass still available has
Grundy number zero exactly when the same position with the pass used has Grundy number one.
We certify the zero and one labels needed in the nine-by-nine corner from the mex recursion.
Outside that corner, the pass is legal. Strong induction matches options with zero labels in
one game to options with one labels in the other, using the row, column and diagonal equivalences
for moves into the corner.

## References

* Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
  INTEGERS 25 (2025), Article G4, pp. 1–13, Definition 12, Lemmas 1 and 3, Theorem 4,
  and Corollary 2 (9). https://math.colgate.edu/~integers/zg4/zg4.pdf
-/

namespace MetaMathlibExt

local notation "G" => wythoffPassGrundy

-- A finite witness for an ordinary move, with diagonal distances indexed from one.
private def queenReaches (x y : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  (∃ u : Fin x, P u y) ∨ (∃ v : Fin y, P x v) ∨
    (∃ d : Fin (min x y), P (x - (d.val + 1)) (y - (d.val + 1)))

private instance {x y : ℕ} {P : ℕ → ℕ → Prop} [DecidableRel P] :
    Decidable (queenReaches x y P) := by
  unfold queenReaches
  infer_instance

private theorem queenReaches_iff {x y : ℕ} {P : ℕ → ℕ → Prop} :
    queenReaches x y P ↔ (∃ u < x, P u y) ∨ (∃ v < y, P x v) ∨
      (∃ t, 1 ≤ t ∧ t ≤ x ∧ t ≤ y ∧ P (x - t) (y - t)) := by
  constructor
  · rintro (⟨u, hu⟩ | ⟨v, hv⟩ | ⟨d, hd⟩)
    · exact Or.inl ⟨u, u.isLt, hu⟩
    · exact Or.inr (Or.inl ⟨v, v.isLt, hv⟩)
    · have h := d.isLt
      have hx := min_le_left x y
      have hy := min_le_right x y
      exact Or.inr (Or.inr ⟨d.val + 1, by omega, by omega, by omega, hd⟩)
  · rintro (⟨u, hu, h⟩ | ⟨v, hv, h⟩ | ⟨t, ht, hx, hy, h⟩)
    · exact Or.inl ⟨⟨u, hu⟩, h⟩
    · exact Or.inr (Or.inl ⟨⟨v, hv⟩, h⟩)
    · have hmin := le_min hx hy
      refine Or.inr (Or.inr ⟨⟨t - 1, by omega⟩, ?_⟩)
      simpa only [show t - 1 + 1 = t by omega] using h

private theorem queenReaches_congr {x y : ℕ} {P Q : ℕ → ℕ → Prop}
    (h : ∀ u v, u ≤ x → v ≤ y → u + v < x + y → (P u v ↔ Q u v)) :
    queenReaches x y P ↔ queenReaches x y Q := by
  rw [queenReaches_iff, queenReaches_iff]
  refine or_congr (exists_congr fun u => and_congr_right fun hu => h u y (by omega) le_rfl
    (by omega)) (or_congr (exists_congr fun v => and_congr_right fun hv => h x v le_rfl
    (by omega) (by omega)) ?_)
  exact exists_congr fun t => and_congr_right fun ht => and_congr_right fun hx =>
    and_congr_right fun hy => h (x - t) (y - t) (Nat.sub_le ..) (Nat.sub_le ..) (by omega)

private theorem queenReaches_or (x y : ℕ) (P Q : ℕ → ℕ → Prop) :
    queenReaches x y (fun u v => P u v ∨ Q u v) ↔ queenReaches x y P ∨ queenReaches x y Q := by
  simp only [queenReaches, exists_or]
  grind only

-- The option values are a finite union of images and at most one extra value, so the
-- set of missing values is nonempty and its infimum is its least element.
private def missingValue (x y : ℕ) (p : Bool) (m : ℕ) : Prop :=
  (¬ queenReaches x y (fun u v => G u v p = m)) ∧ (p = true → 0 < x + y → G x y false ≠ m)

private theorem grundy_eq_iff_missing (x y : ℕ) (p : Bool) (n : ℕ) :
    G x y p = n ↔ missingValue x y p n ∧ ∀ m < n, ¬ missingValue x y p m := by
  let values : Finset ℕ :=
    (Finset.univ.image fun u : Fin x => G u y p) ∪
    (Finset.univ.image fun v : Fin y => G x v p) ∪
    (Finset.univ.image fun d : Fin (min x y) => G (x - (d.val + 1)) (y - (d.val + 1)) p) ∪
    (if p = true ∧ 0 < x + y then {G x y false} else ∅)
  have hmove (m : ℕ) :
      m ∈ (if p = true ∧ 0 < x + y then {G x y false} else ∅ : Finset ℕ) ↔
        p = true ∧ 0 < x + y ∧ G x y false = m := by
    by_cases h : p = true ∧ 0 < x + y <;> simp [h, ← and_assoc, eq_comm]
  have hmem (m : ℕ) : m ∉ values ↔ missingValue x y p m := by
    simp only [values, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      hmove, or_assoc, missingValue, queenReaches]
    grind only
  have hnonempty : {m | missingValue x y p m}.Nonempty := by
    obtain ⟨m, hm⟩ := values.exists_notMem
    exact ⟨m, (hmem m).mp hm⟩
  have hrec : G x y p = sInf {m | missingValue x y p m} := by
    change wythoffExtraMoveGrundy true x y p = _
    rw [wythoffExtraMoveGrundy_eq]
    congr 1
    ext m
    simp only [Set.mem_ofPred_eq, missingValue, queenReaches_iff, not_or, not_exists, not_and,
      Bool.true_eq_false, false_or, and_assoc]
  classical
  rw [hrec, Nat.sInf_def hnonempty]
  exact Nat.find_eq_iff (p := missingValue x y p) hnonempty

private theorem classical_zero (x y : ℕ) :
    G x y false = 0 ↔ ¬ queenReaches x y (fun u v => G u v false = 0) := by
  rw [grundy_eq_iff_missing]
  simp [missingValue]

private theorem classical_one (x y : ℕ) :
    G x y false = 1 ↔ (¬ queenReaches x y (fun u v => G u v false = 1)) ∧ G x y false ≠ 0 := by
  have h0 : (∀ m < (1 : ℕ), ¬ missingValue x y false m) ↔ G x y false ≠ 0 := by
    have hz : G x y false = 0 ↔ missingValue x y false 0 := by simp [grundy_eq_iff_missing]
    rw [ne_eq, hz]
    exact ⟨fun h => h 0 Nat.zero_lt_one, fun h m hm => by rwa [show m = 0 by omega]⟩
  rw [grundy_eq_iff_missing, h0]
  simp [missingValue]

private theorem pass_zero (x y : ℕ) :
    G x y true = 0 ↔
      (¬ queenReaches x y (fun u v => G u v true = 0)) ∧ (0 < x + y → G x y false ≠ 0) := by
  rw [grundy_eq_iff_missing]
  simp [missingValue]

-- The corner labels satisfy the local mex rules. Only the two coordinates, not the
-- noncomputable Grundy values, are enumerated here.
private theorem corner_steps : ∀ x y : Fin 9,
    (((x.val, y.val) ∈ wythoffPassSetA) ↔
      ¬ queenReaches x y (fun u v => (u, v) ∈ wythoffPassSetA)) ∧
    (((x.val, y.val) ∈ wythoffPassSetC) ↔
      (¬ queenReaches x y (fun u v => (u, v) ∈ wythoffPassSetC)) ∧
        (x.val, y.val) ∉ wythoffPassSetA) ∧
    (((x.val, y.val) ∈ wythoffPassSetB) ↔
      (¬ queenReaches x y (fun u v => (u, v) ∈ wythoffPassSetB)) ∧
        (0 < x.val + y.val → (x.val, y.val) ∉ wythoffPassSetA)) := by
  decide +kernel

private theorem corner_labels (x y : ℕ) (hx : x < 9) (hy : y < 9) :
    (G x y false = 0 ↔ (x, y) ∈ wythoffPassSetA) ∧
    (G x y false = 1 ↔ (x, y) ∈ wythoffPassSetC) ∧
    (G x y true = 0 ↔ (x, y) ∈ wythoffPassSetB) := by
  obtain ⟨ha, hc, hb⟩ := corner_steps ⟨x, hx⟩ ⟨y, hy⟩
  have ih (u v : ℕ) (hu : u ≤ x) (hv : v ≤ y) (hlt : u + v < x + y) :=
    corner_labels u v (by omega) (by omega)
  have hA : G x y false = 0 ↔ (x, y) ∈ wythoffPassSetA :=
    (classical_zero x y).trans ((not_congr (queenReaches_congr fun u v hu hv hlt =>
      (ih u v hu hv hlt).1)).trans ha.symm)
  refine ⟨hA, ?_, ?_⟩
  · rw [classical_one, hc]
    exact and_congr (not_congr (queenReaches_congr fun u v hu hv hlt =>
      (ih u v hu hv hlt).2.1)) (not_congr hA)
  · rw [pass_zero, hb]
    exact and_congr (not_congr (queenReaches_congr fun u v hu hv hlt =>
      (ih u v hu hv hlt).2.2)) (imp_congr_right fun _ => not_congr hA)
termination_by x + y
decreasing_by omega

private theorem queenReaches_split (x y : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ q ∈ S, q.1 < 9 ∧ q.2 < 9) (P : ℕ → ℕ → Prop)
    (hP : ∀ u v, u < 9 → v < 9 → (P u v ↔ (u, v) ∈ S)) :
    queenReaches x y P ↔ queenReaches x y (fun u v => (u, v) ∈ S) ∨
      queenReaches x y (fun u v => (9 ≤ u ∨ 9 ≤ v) ∧ P u v) := by
  rw [← queenReaches_or]
  apply queenReaches_congr
  intro u v _ _ _
  by_cases h : u < 9 ∧ v < 9
  · have hn : ¬(9 ≤ u ∨ 9 ≤ v) := by omega
    simpa only [hn, false_and, or_false] using hP u v h.1 h.2
  · have ho : 9 ≤ u ∨ 9 ≤ v := by omega
    have hn : (u, v) ∉ S := fun hm => h (hS (u, v) hm)
    simp [ho, hn]

private theorem queenReaches_corner_iff (x y : ℕ) (hxy : 9 ≤ x ∨ 9 ≤ y) :
    queenReaches x y (fun u v => (u, v) ∈ wythoffPassSetB) ↔
      queenReaches x y (fun u v => (u, v) ∈ wythoffPassSetC) := by
  simp only [queenReaches_iff]
  obtain ⟨hrow, hcol, hdiag⟩ := wythoffPass_moves_meet_setB_iff_setC x y hxy
  exact or_congr hrow (or_congr hcol hdiag)

/-- **Away from the corner, P-positions with a pass are Wythoff's Grundy-one positions.** Let
$\mathcal{G}_1(x, y, p)$ be the Grundy numbers of Wythoff's game with a pass, where $p = 1$ means
the pass is still available and $p = 0$ means it has been used, so that $\mathcal{G}_1(x, y, 0)$
is the Grundy number of $(x, y)$ in classical Wythoff's game. If $x \ge 9$ or $y \ge 9$, then
$\mathcal{G}_1(x, y, 1) = 0$ if and only if $\mathcal{G}_1(x, y, 0) = 1$.

Source: Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
INTEGERS 25 (2025), Article G4, Corollary 2 (`integers-2025-G4-cor-2`). -/
public theorem wythoffPassGrundy_true_eq_zero_iff (x y : ℕ) (hxy : 9 ≤ x ∨ 9 ≤ y) :
    wythoffPassGrundy x y true = 0 ↔ wythoffPassGrundy x y false = 1 := by
  have hp : 0 < x + y := by omega
  rw [pass_zero, classical_one]
  simp only [hp, true_implies]
  refine and_congr_left' (not_congr ?_)
  rw [queenReaches_split x y wythoffPassSetB (by decide) _
      (fun u v hu hv => (corner_labels u v hu hv).2.2),
    queenReaches_split x y wythoffPassSetC (by decide) _
      (fun u v hu hv => (corner_labels u v hu hv).2.1)]
  refine or_congr (queenReaches_corner_iff x y hxy) (queenReaches_congr fun u v _ _ hlt => ?_)
  exact and_congr_right fun ho => wythoffPassGrundy_true_eq_zero_iff u v ho
termination_by x + y
decreasing_by omega

end MetaMathlibExt
