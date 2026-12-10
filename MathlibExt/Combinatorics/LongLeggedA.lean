/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import MathlibExt.Combinatorics.ThreeChain
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Plane regions cut by long-legged A's

A long-legged A is the union of two rays from a common tip and a crossbar segment joining a point
of each ray other than the tip. The largest number of regions into which `n` long-legged A's can
divide the plane is `1 + 2 * n + 9 * n.choose 2 = (9 * n ^ 2 - 5 * n + 2) / 2`
(`isGreatest_planeRegionCount_longLeggedA`).

## Implementation notes

Both bounds are derived here. The paper's sketch slides the crossbars to turn an optimal
arrangement of A's into one of 3-armed V's, whose count it proves separately.

* Upper bound: as for 3-chains, each new A adds at most one region per earlier piece along each
  of its three pieces, plus one for its second arm, which starts on the first, and one for its
  crossbar, which joins the two arms. The cutting bounds are those of
  `MathlibExt.Combinatorics.ThreeArmedV` and `MathlibExt.Combinatorics.ThreeChain`.
* Lower bound: the `i`-th A lies on the lines `x = s ^ (i + 1) + o_j + y * (8 * i + e_j)` with
  `o = (0, 4, 3)` and `e = (0, 2, 3)`. Its tip is at height `-2`, the ends of its crossbar are at
  heights `-1` and `1`, and lines of different A's cross at heights strictly between `-1` and
  `1`, so every crossing lies on the A's. For all but finitely many `s` no three of the `3 * n`
  lines meet, so they divide the plane into `1 + 3 * n + (3 * n).choose 2` regions. The A's leave
  out four rays of their lines each, and no other line meets such a ray beyond its start, so
  removing these rays loses at most `4 * n` regions. This adapts the construction for 3-chains in
  `MathlibExt.Combinatorics.ThreeChain` to other lines.

Helpers are private and undocumented.

## References

* D. O. H. Cutler, J. Karlsson and N. J. A. Sloane, *Cutting a Pancake with an Exotic Knife*,
  Journal of Integer Sequences 29 (2026), Article 26.4.5: p. 19, Section 9 (the definition and
  Theorem 1, with its sketch of proof).
-/

namespace MetaMathlibExt.LongLeggedA

open Set isGreatest_planeRegionCount_threeArmedV isGreatest_planeRegionCount_threeChain

/-! ## The upper bound -/

-- The long-legged A with tip `c`, arms along `u₁` and `u₂`, and crossbar from `c + a • u₁` to
-- `c + b • u₂`.
private def figure (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  ray c u₁ ∪ ray c u₂ ∪ segment ℝ (c + a • u₁) (c + b • u₂)

private def piece (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (j : Fin 3) : Set (ℝ × ℝ) :=
  ![ray c u₁, ray c u₂, segment ℝ (c + a • u₁) (c + b • u₂)] j

private theorem piece_convex (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (j : Fin 3) :
    Convex ℝ (piece c u₁ u₂ a b j) := by
  fin_cases j
  · exact ray_convex c u₁
  · exact ray_convex c u₂
  · exact convex_segment _ _

private theorem piece_closed (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (j : Fin 3) : IsClosed (piece c u₁ u₂ a b j) := by
  fin_cases j
  · exact ray_closed _ _ hu₁
  · exact ray_closed _ _ hu₂
  · change IsClosed (segment ℝ (c + a • u₁) (c + b • u₂))
    exact IsCompact.isClosed (by
      rw [segment_eq_image']
      exact isCompact_Icc.image (by fun_prop))

private theorem pieces_eq (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) :
    (⋃ j, piece c u₁ u₂ a b j) = figure c u₁ u₂ a b := by
  simp [piece, figure, iUnion_fin_add_one_eq_iUnion_succ, union_assoc]

private theorem mem_ray_of_nonneg (c u : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : c + s • u ∈ ray c u :=
  ⟨s, hs, rfl⟩

-- Cutting along the two arms and then the crossbar adds at most one region per earlier piece
-- for each of the three, plus one for the second arm and one for the crossbar.
private theorem added_figure_bound {ι : Type*} [Fintype ι] (B : ι → Set (ℝ × ℝ))
    (hB : ∀ i, Convex ℝ (B i)) (hc : ∀ i, IsClosed (B i))
    (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (regions ((⋃ i, B i) ∪ figure c u₁ u₂ a b)ᶜ).encard ≤
      (regions (⋃ i, B i)ᶜ).encard + (3 * Fintype.card ι + 2 : ℕ) := by
  let K := ⋃ i, B i
  let B' : Option ι → Set (ℝ × ℝ) := fun i => i.elim (ray c u₁) B
  have hB' : ∀ i, Convex ℝ (B' i) := by
    rintro (_ | i)
    · exact ray_convex _ _
    · exact hB i
  have hK : IsClosed K := isClosed_iUnion_of_finite hc
  have hK' := hK.union (ray_closed c u₁ hu₁)
  have hK'' := hK'.union (ray_closed c u₂ hu₂)
  have hB'eq : K ∪ ray c u₁ = ⋃ i, B' i := by rw [iUnion_option]; exact union_comm _ _
  have h₀ := ray_union_bound hK.isOpen_compl c u₁ hu₁ B (fun i => convex_trace c u₁ (hB i))
    (compl_compl K)
  have h₁ := ray_union_bound hK'.isOpen_compl c u₂ hu₂ B' (fun i => convex_trace c u₂ (hB' i))
    ((compl_compl _).trans hB'eq)
  have h₂ := segment_bound hK''.isOpen_compl (c + a • u₁) (c + b • u₂)
    (fun h => h (Or.inl (Or.inr (mem_ray_of_nonneg c u₁ ha))))
    B' hB' (ray c u₂) (ray_convex c u₂) (mem_ray_of_nonneg c u₂ hb)
    (by rw [compl_compl, hB'eq])
  have hs (K S : Set (ℝ × ℝ)) : Kᶜ \ S = (K ∪ S)ᶜ := by ext; simp
  rw [hs] at h₀ h₁ h₂
  rw [show K ∪ figure c u₁ u₂ a b =
      K ∪ ray c u₁ ∪ ray c u₂ ∪ segment ℝ (c + a • u₁) (c + b • u₂) by
    dsimp [figure]; ac_rfl]
  refine h₂.trans ((add_le_add_left h₁ _).trans
    ((add_le_add_left (add_le_add_left h₀ _) _).trans ?_))
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact le_of_eq (by ring)

private theorem all_figures_bound {n : ℕ} (c u₁ u₂ : Fin n → ℝ × ℝ) (a b : Fin n → ℝ)
    (h : ∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) :
    (regions (⋃ i, figure (c i) (u₁ i) (u₂ i) (a i) (b i))ᶜ).encard ≤
      (1 + 2 * n + 9 * n.choose 2 : ℕ) := by
  classical
  let K (s : Finset (Fin n)) := ⋃ i ∈ s, figure (c i) (u₁ i) (u₂ i) (a i) (b i)
  have hbase : regions (univ : Set (ℝ × ℝ)) = {univ} := by
    ext x
    simp [regions, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have hK (s : Finset (Fin n)) :
      (regions (K s)ᶜ).encard ≤ (1 + 2 * s.card + 9 * s.card.choose 2 : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp [K, hbase]
    | @insert i s his ih =>
      let B (x : s × Fin 3) := piece (c x.1) (u₁ x.1) (u₂ x.1) (a x.1) (b x.1) x.2
      have heq : (⋃ x, B x) = K s := by
        simp only [B, K, iUnion_prod', pieces_eq, iUnion_subtype]
      have hKi : K (insert i s) = K s ∪ figure (c i) (u₁ i) (u₂ i) (a i) (b i) := by
        change (⋃ x ∈ insert i s, figure (c x) (u₁ x) (u₂ x) (a x) (b x)) =
          (⋃ x ∈ s, figure (c x) (u₁ x) (u₂ x) (a x) (b x)) ∪
            figure (c i) (u₁ i) (u₂ i) (a i) (b i)
        rw [Finset.set_biUnion_insert, union_comm]
      have hi := added_figure_bound B (fun x => piece_convex _ _ _ _ _ _) (fun x =>
        piece_closed _ _ _ _ _ (h x.1).1 (h x.1).2.1 _) (c i) (u₁ i) (u₂ i) (a i) (b i)
        (h i).1 (h i).2.1 (h i).2.2.1.le (h i).2.2.2.le
      rw [heq, ← hKi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hi
      refine hi.trans ((add_le_add_left ih _).trans ?_)
      rw [← Nat.cast_add, Finset.card_insert_of_notMem his, Nat.choose_succ_succ' _ 1,
        Nat.choose_one_right, Nat.cast_le]
      simp only [show 1 + 1 = 2 from rfl]
      omega
  simpa [K] using hK Finset.univ

/-! ## A simple arrangement of supporting lines -/

-- The point at height `t` of line `a` of the family `x = b a + y * m a`.
private def atHeight {α : Type*} (b m : α → ℝ) (a : α) (t : ℝ) : ℝ × ℝ := (lineAt b m a t, t)

-- The points of line `a` whose heights lie in `D`.
private def stroke {α : Type*} (b m : α → ℝ) (a : α) (D : Set ℝ) : Set (ℝ × ℝ) :=
  lineSet (b a) (m a) ∩ Prod.snd ⁻¹' D

private def sign (up : Bool) : ℝ := if up then 1 else -1

private def reach (up : Bool) (h : ℝ) : Set ℝ := if up then Ici h else Iic h

private theorem along {α : Type*} (b m : α → ℝ) (a : α) (h r : ℝ) (up : Bool) :
    atHeight b m a h + r • (sign up • (m a, (1 : ℝ))) = atHeight b m a (h + r * sign up) := by
  apply Prod.ext <;> simp [atHeight, lineAt]
  ring

-- The ray up or down a line from its point at height `h`.
private theorem ray_eq_stroke {α : Type*} (b m : α → ℝ) (a : α) (h : ℝ) (up : Bool) :
    ray (atHeight b m a h) (sign up • (m a, (1 : ℝ))) = stroke b m a (reach up h) := by
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp only [along]
    refine ⟨rfl, ?_⟩
    change h + r * sign up ∈ reach up h
    cases up <;> simpa [reach, sign] using hr
  · rintro ⟨hz, ht⟩
    change z.1 = b a + z.2 * m a at hz
    have heq : atHeight b m a z.2 = z := Prod.ext hz.symm rfl
    cases up
    · refine ⟨h - z.2, sub_nonneg.2 (show z.2 ≤ h from ht), ?_⟩
      simp only [along]; simpa [sign] using heq
    · refine ⟨z.2 - h, sub_nonneg.2 (show h ≤ z.2 from ht), ?_⟩
      simp only [along]; simpa [sign] using heq

-- The segment of a line between its points at heights `h₁ < h₂`.
private theorem segment_eq_stroke {α : Type*} (b m : α → ℝ) (a : α) {h₁ h₂ : ℝ}
    (hh : h₁ < h₂) :
    segment ℝ (atHeight b m a h₁) (atHeight b m a h₂) = stroke b m a (Icc h₁ h₂) := by
  rw [segment_eq_image']
  ext z
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    constructor
    · change _ + _ * (_ - _) = _ + (_ + _ * (_ - _)) * _
      dsimp [atHeight, lineAt]
      ring
    · change h₁ ≤ h₁ + t * (h₂ - h₁) ∧ h₁ + t * (h₂ - h₁) ≤ h₂
      constructor <;> nlinarith
  · rintro ⟨hz, ht⟩
    change z.1 = b a + z.2 * m a at hz
    obtain ⟨hl, hu⟩ := ht
    have hd : 0 < h₂ - h₁ := sub_pos.2 hh
    refine ⟨(z.2 - h₁) / (h₂ - h₁), ⟨div_nonneg (by change h₁ ≤ z.2 at hl; linarith) hd.le,
      (div_le_one hd).2 (by change z.2 ≤ h₂ at hu; linarith)⟩, ?_⟩
    apply Prod.ext <;> simp [atHeight, lineAt, hz] <;> field_simp <;> ring

-- Line `(i, j)` carries the arm along the first direction (`j = 0`), the arm along the second
-- direction (`j = 1`) or the crossbar (`j = 2`) of the `i`-th A.
private abbrev Strand (n : ℕ) := Fin n × Fin 3

-- Slopes `8 i`, `8 i + 2`, `8 i + 3` and offsets `0`, `4`, `3` put the tip of the `i`-th A at
-- height `-2` and the ends of its crossbar at heights `-1` and `1`.
private def lift (j : Fin 3) : ℕ := ![0, 2, 3] j

private def slope {n : ℕ} (a : Strand n) : ℝ := (8 * a.1.val + lift a.2 : ℕ)

private def offset (j : Fin 3) : ℝ := ![0, 4, 3] j

private def intercept {n : ℕ} (s : ℝ) (a : Strand n) : ℝ := s ^ (a.1.val + 1) + offset a.2

private theorem slope_inj {n : ℕ} : Function.Injective (@slope n) := by
  rintro ⟨i, j⟩ ⟨i', k⟩ he
  have h : 8 * i.val + lift j = 8 * i'.val + lift k := by
    unfold slope at he
    exact_mod_cast he
  fin_cases j <;> fin_cases k <;> simp [lift, Prod.ext_iff, Fin.ext_iff] at h ⊢ <;> omega

-- The heights kept on each line: above the tip on the arms, between the ends on the crossbar.
private def domain (j : Fin 3) : Set ℝ := ![Ici (-2), Ici (-2), Icc (-1) 1] j

private theorem domain_ge {j : Fin 3} {t : ℝ} (ht : t ∈ domain j) : -2 ≤ t := by
  fin_cases j
  · exact ht
  · exact ht
  · exact le_trans (by norm_num) (show (-1 : ℝ) ≤ t from ht.1)

-- Distinct lines cross only at heights kept on both: inside `(-1, 1)` for different A's, and
-- at `-2`, `-1` or `1` (the tip and the ends of the crossbar) within one A.
private theorem cross_mem_domain {n : ℕ} {s : ℝ} (hs : s ∈ Ioo 0 1) {a b : Strand n}
    (hab : a ≠ b) {t : ℝ}
    (he : lineAt (intercept s) slope a t = lineAt (intercept s) slope b t) :
    t ∈ domain a.2 := by
  have hpos (i : Fin n) : 0 < s ^ (i.val + 1) := pow_pos hs.1 _
  have hlt (i : Fin n) : s ^ (i.val + 1) < 1 := pow_lt_one₀ hs.1.le hs.2 (by omega)
  have hoff (j : Fin 3) : 0 ≤ offset j ∧ offset j ≤ 4 := by
    fin_cases j <;> norm_num [offset]
  have hlift (j : Fin 3) : lift j ≤ 3 := by
    fin_cases j <;> simp [lift]
  have hsep (a b : Strand n) (hh : a.1 < b.1) : slope a + 5 ≤ slope b := by
    have h₁ := hlift a.2
    have h₂ : a.1.val < b.1.val := hh
    unfold slope
    exact_mod_cast (show 8 * a.1.val + lift a.2 + 5 ≤ 8 * b.1.val + lift b.2 by omega)
  have hdiff (a b : Strand n) : intercept s a - intercept s b < 5 := by
    simp only [intercept]
    linarith [hpos b.1, hlt a.1, (hoff a.2).2, (hoff b.2).1]
  have hdom (j : Fin 3) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : x ∈ domain j := by
    obtain ⟨h₁, h₂⟩ := hx
    fin_cases j
    · change (-2 : ℝ) ≤ x; linarith
    · change (-2 : ℝ) ≤ x; linarith
    · change (-1 : ℝ) ≤ x ∧ x ≤ 1; constructor <;> linarith
  have different_groups (a b : Strand n) (hh : a.1 < b.1)
      (he : lineAt (intercept s) slope a t = lineAt (intercept s) slope b t) :
      t ∈ Ioo (-1) 1 := by
    dsimp [lineAt] at he
    have hg := hsep a b hh
    constructor
    · by_contra! hn
      nlinarith [hdiff b a, mul_nonpos_of_nonpos_of_nonneg (show t + 1 ≤ 0 by linarith)
        (show 0 ≤ slope b - slope a by linarith)]
    · by_contra! hn
      nlinarith [hdiff a b, mul_nonneg (show 0 ≤ t - 1 by linarith)
        (show 0 ≤ slope b - slope a by linarith)]
  rcases lt_trichotomy a.1 b.1 with hh | hh | hh
  · exact hdom a.2 (different_groups a b hh he)
  · obtain ⟨i, j⟩ := a
    obtain ⟨i', k⟩ := b
    change i = i' at hh
    subst i'
    fin_cases j <;> fin_cases k <;> first | exact (hab rfl).elim |
      (norm_num [lineAt, intercept, offset, slope, lift, domain, Fin.isValue] at he ⊢;
        (try constructor) <;> linarith)
  · exact hdom a.2 (different_groups b a hh he.symm)

open Polynomial in
private noncomputable def ordinate {n : ℕ} (a : Strand n) : ℝ[X] :=
  X ^ (a.1.val + 1) + C (offset a.2)

open Polynomial in
private noncomputable def determinant {n : ℕ} (a b c : Strand n) : ℝ[X] :=
  ordinate a * C (slope b - slope c) + ordinate b * C (slope c - slope a) +
    ordinate c * C (slope a - slope b)

open Polynomial in
private theorem determinant_ne {n : ℕ} (a b c : Strand n) (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) : determinant a b c ≠ 0 := by
  have coef (a b c : Strand n) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) :
      (determinant a b c).coeff (a.1.val + 1) = slope b - slope c := by
    have hb : a.1.val ≠ b.1.val := fun he => hab (Fin.ext he)
    have hc : a.1.val ≠ c.1.val := fun he => hac (Fin.ext he)
    simp only [determinant, ordinate, coeff_add, coeff_mul_C, coeff_X_pow]
    simp [hb, hc]
  have single (a b c : Strand n) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b ≠ c) :
      determinant a b c ≠ 0 := by
    intro he
    have h := coef a b c hab hac
    rw [he, coeff_zero, eq_comm, sub_eq_zero] at h
    exact hbc (slope_inj h)
  have cyc (a b c : Strand n) : determinant a b c = determinant b c a := by
    unfold determinant
    abel
  by_cases ha : a.1 = b.1
  · by_cases hb : b.1 = c.1
    · obtain ⟨i, j⟩ := a
      obtain ⟨i', k⟩ := b
      obtain ⟨i'', l⟩ := c
      change i = i' at ha
      change i' = i'' at hb
      subst i'; subst i''
      intro he
      have h := congrArg (fun f : ℝ[X] => f.eval 0) he
      simp only [determinant, ordinate, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        eval_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, zero_add] at h
      fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | exact (hab rfl).elim | exact (hbc rfl).elim | exact (hca rfl).elim |
          (norm_num [slope, offset, lift, Fin.isValue] at h)
    · rw [cyc, cyc b]
      exact single c a b (by simpa [ha] using Ne.symm hb) (Ne.symm hb) hab
  · by_cases hc : a.1 = c.1
    · rw [cyc]
      exact single b c a (hc ▸ Ne.symm ha) (Ne.symm ha) hca
    · exact single a b c ha hc hbc

-- A triple concurrence makes `s` a root of a nonzero determinant polynomial, so all but
-- finitely many `s` give lines with no three through one point.
open Polynomial in
private theorem choose_intercepts (n : ℕ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ (a b c : Strand n) (t : ℝ),
      a ≠ b → lineAt (intercept s) slope a t = lineAt (intercept s) slope b t →
      lineAt (intercept s) slope c t = lineAt (intercept s) slope a t → c = a ∨ c = b := by
  classical
  let fs := (Finset.univ : Finset (Strand n × Strand n × Strand n)).image
    (fun x => determinant x.1 x.2.1 x.2.2)
  let bad := ⋃ f ∈ (fs.erase 0 : Finset ℝ[X]), {x | f.IsRoot x}
  have hbad : bad.Finite := (fs.erase 0).finite_toSet.biUnion (fun f hf =>
    finite_setOfPred_isRoot (Finset.mem_erase.1 hf).1)
  obtain ⟨s, hs, hs'⟩ := (Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finite hbad
  refine ⟨s, hs, ?_⟩
  intro a b c t hab h₁ h₂
  by_contra! h
  have hf : determinant a b c ∈ fs.erase 0 := Finset.mem_erase.mpr
    ⟨determinant_ne a b c hab h.2.symm h.1,
      Finset.mem_image.mpr ⟨(a, b, c), Finset.mem_univ _, rfl⟩⟩
  apply hs' (mem_iUnion₂_of_mem hf ?_)
  change (determinant a b c).eval s = 0
  simp only [determinant, ordinate, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  dsimp [lineAt, intercept] at h₁ h₂
  linear_combination (slope a - slope c) * h₁ + (slope a - slope b) * h₂

private theorem full_lower {n : ℕ} {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hsimple : ∀ (a b c : Strand n) (t : ℝ),
      a ≠ b → lineAt (intercept s) slope a t = lineAt (intercept s) slope b t →
      lineAt (intercept s) slope c t = lineAt (intercept s) slope a t → c = a ∨ c = b) :
    ((1 + n * 3 + (n * 3).choose 2 : ℕ) : ℕ∞) ≤
      (regions (⋃ a : Strand n, lineSet (intercept s a) (slope a))ᶜ).encard := by
  let t (e : Cross (@slope n)) :=
    (intercept s e.val.1 - intercept s e.val.2) / (slope e.val.2 - slope e.val.1)
  let z (e : Cross (@slope n)) := atHeight (intercept s) slope e.val.1 (t e)
  have he (e : Cross (@slope n)) :
      lineAt (intercept s) slope e.val.1 (t e) = lineAt (intercept s) slope e.val.2 (t e) := by
    have h := div_mul_cancel₀ (intercept s e.val.1 - intercept s e.val.2) (sub_pos.2 e.2).ne'
    dsimp [lineAt, t]
    linear_combination -h
  have hne (e : Cross (@slope n)) : e.val.1 ≠ e.val.2 := fun h => e.2.ne (congrArg slope h)
  have h := line_arrangement_lower (intercept s) slope slope_inj z (-3)
    (fun e => by
      change (-3 : ℝ) < t e
      linarith [domain_ge (cross_mem_domain hs (hne e) (he e))])
    (fun _ => rfl) (fun e => (he e).symm)
    (fun e c hc => hsimple _ _ c _ (hne e) (he e) hc)
    (fun a b h => by
      by_contra hh
      have h' := domain_ge (cross_mem_domain hs hh h)
      norm_num at h')
  simpa [Strand, Fintype.card_prod] using h

/-! ## The A's and the rays they leave out -/

private def core {n : ℕ} (s : ℝ) : Set (ℝ × ℝ) :=
  ⋃ a : Strand n, stroke (intercept s) slope a (domain a.2)

private theorem closed_core (n : ℕ) (s : ℝ) : IsClosed (@core n s) := by
  apply isClosed_iUnion_of_finite
  intro a
  apply IsClosed.inter (isClosed_eq continuous_fst (by fun_prop))
  apply IsClosed.preimage continuous_snd
  obtain ⟨i, j⟩ := a
  fin_cases j
  · exact isClosed_Ici
  · exact isClosed_Ici
  · exact isClosed_Icc

private def tip {n : ℕ} (s : ℝ) (i : Fin n) : ℝ × ℝ := atHeight (intercept s) slope (i, 0) (-2)

private def arm {n : ℕ} (i : Fin n) (j : Fin 3) : ℝ × ℝ := (slope (i, j), 1)

private theorem core_eq_figures (n : ℕ) (s : ℝ) :
    @core n s = ⋃ i : Fin n, figure (tip s i) (arm i 0) (arm i 1) 1 3 := by
  rw [core, iUnion_prod']
  congr 1; funext i
  have h₁ : tip s i = atHeight (intercept s) slope (i, 1) (-2) := by
    refine Prod.ext ?_ rfl
    simp [tip, atHeight, lineAt, intercept, slope, offset, lift]; ring
  have hp : tip s i + (1 : ℝ) • arm i 0 = atHeight (intercept s) slope (i, 2) (-1) := by
    refine Prod.ext ?_ (by simp [tip, arm, atHeight]; norm_num)
    simp [tip, arm, atHeight, lineAt, intercept, slope, offset, lift]; ring
  have hq : tip s i + (3 : ℝ) • arm i 1 = atHeight (intercept s) slope (i, 2) 1 := by
    rw [h₁]
    refine Prod.ext ?_ (by simp [arm, atHeight]; norm_num)
    simp [arm, atHeight, lineAt, intercept, slope, offset, lift]; ring
  have r₀ := ray_eq_stroke (intercept s) slope (i, 0) (-2) true
  have r₁ := ray_eq_stroke (intercept s) slope (i, 1) (-2) true
  simp only [sign, ↓reduceIte, one_smul, reach] at r₀ r₁
  change _ = ray (tip s i) (arm i 0) ∪ ray (tip s i) (arm i 1) ∪
    segment ℝ (tip s i + (1 : ℝ) • arm i 0) (tip s i + (3 : ℝ) • arm i 1)
  rw [hp, hq, segment_eq_stroke (intercept s) slope (i, 2) (by norm_num : (-1 : ℝ) < 1)]
  rw [show ray (tip s i) (arm i 0) = stroke (intercept s) slope (i, 0) (Ici (-2)) from r₀,
    show ray (tip s i) (arm i 1) = stroke (intercept s) slope (i, 1) (Ici (-2)) from h₁ ▸ r₁]
  simp [iUnion_fin_add_one_eq_iUnion_succ, domain, union_assoc]

-- Each A leaves out four rays of its lines: below the tip on both arms' lines, and beyond
-- both ends of the crossbar.
private abbrev Tail (n : ℕ) := Fin n × Fin 4

private def tailLine (k : Fin 4) : Fin 3 := ![0, 1, 2, 2] k

private def tailUp (k : Fin 4) : Bool := ![false, false, false, true] k

private def tailStart (k : Fin 4) : ℝ := ![-2, -2, -1, 1] k

private def strand {n : ℕ} (a : Tail n) : Strand n := (a.1, tailLine a.2)

private def tailTip {n : ℕ} (s : ℝ) (a : Tail n) : ℝ × ℝ :=
  atHeight (intercept s) slope (strand a) (tailStart a.2)

private def tailDir {n : ℕ} (a : Tail n) : ℝ × ℝ := sign (tailUp a.2) • (slope (strand a), 1)

private theorem tail_dir_ne {n : ℕ} (a : Tail n) : tailDir a ≠ 0 := by
  intro hz
  have h := congrArg Prod.snd hz
  rcases a with ⟨i, k⟩
  fin_cases k <;> norm_num [tailDir, sign, tailUp] at h

-- Beyond its start, a tail leaves the kept heights of its line.
private theorem tail_out {n : ℕ} (a : Tail n) (r : ℝ) (hr : 0 < r) :
    tailStart a.2 + r * sign (tailUp a.2) ∉ domain (tailLine a.2) := by
  rcases a with ⟨i, k⟩
  fin_cases k <;> norm_num [tailStart, sign, tailUp, tailLine, domain] <;> intros <;> linarith

private theorem core_and_tails (n : ℕ) (s : ℝ) :
    @core n s ∪ ⋃ a : Tail n, ray (tailTip s a) (tailDir a) =
      ⋃ a : Strand n, lineSet (intercept s a) (slope a) := by
  have htail (a : Tail n) := ray_eq_stroke (intercept s) slope (strand a) (tailStart a.2)
    (tailUp a.2)
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion_of_mem a ha.1
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion_of_mem (strand a) ((htail a) ▸ ha : p ∈ stroke _ _ _ _).1
  · rintro hp
    obtain ⟨⟨i, j⟩, hi⟩ := mem_iUnion.1 hp
    by_cases h : p.2 ∈ domain j
    · exact Or.inl (mem_iUnion_of_mem (i, j) ⟨hi, h⟩)
    · refine Or.inr ?_
      have hh (k : Fin 4) (hj : tailLine k = j) (ht : p.2 ∈ reach (tailUp k) (tailStart k)) :
          p ∈ ⋃ a : Tail n, ray (tailTip s a) (tailDir a) :=
        mem_iUnion_of_mem (i, k) ((htail (i, k)).ge ⟨by subst hj; exact hi, ht⟩)
      fin_cases j
      · exact hh 0 rfl (by
          simp only [reach, tailUp, tailStart]
          simpa [domain] using le_of_lt (not_le.1 h))
      · exact hh 1 rfl (by
          simp only [reach, tailUp, tailStart]
          simpa [domain] using le_of_lt (not_le.1 h))
      · change ¬ (-1 ≤ p.2 ∧ p.2 ≤ 1) at h
        rcases le_or_gt (-1) p.2 with h' | h'
        · exact hh 3 rfl (by
            simp only [reach, tailUp, tailStart]
            simpa using le_of_lt (not_le.1 fun h'' => h ⟨h', h''⟩))
        · exact hh 2 rfl (by
            simp only [reach, tailUp, tailStart]
            simpa using h'.le)

-- No other line meets a tail beyond its start, so each tail adds at most one region.
private theorem tails_bound {n : ℕ} {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (regions (⋃ a : Strand n, lineSet (intercept s a) (slope a))ᶜ).encard ≤
      (regions (@core n s)ᶜ).encard + ↑(4 * n : ℕ) := by
  have htrace (a : Tail n) (r : ℝ) (hr : 0 < r) (c : Strand n)
      (hc : tailTip s a + r • tailDir a ∈ lineSet (intercept s c) (slope c)) : strand a = c := by
    change atHeight _ _ (strand a) (tailStart a.2) + r • _ ∈ _ at hc
    rw [tailDir, along] at hc
    by_contra h
    exact tail_out a r hr (cross_mem_domain hs h hc)
  have h := extend_rays (@core n s) (closed_core n s) (tailTip s) tailDir tail_dir_ne (by
    intro a
    apply mem_iUnion_of_mem (strand a)
    refine ⟨rfl, ?_⟩
    rcases a with ⟨i, k⟩
    fin_cases k <;> norm_num [strand, tailLine, tailStart, domain, tailTip, atHeight, Fin.isValue])
    (by
      intro a r hr hk
      obtain ⟨c, hc⟩ := mem_iUnion.1 hk
      have he := htrace a r hr c hc.1
      subst c
      have ht := hc.2
      change (tailStart a.2 + r * (sign (tailUp a.2) * 1)) ∈ domain (strand a).2 at ht
      rw [mul_one] at ht
      exact tail_out a r hr ht)
    (by
      intro a b hab r hr hmem
      rw [show ray (tailTip s b) (tailDir b) = _ from
        ray_eq_stroke (intercept s) slope (strand b) (tailStart b.2) (tailUp b.2)] at hmem
      have he := htrace a r hr (strand b) hmem.1
      have ht := hmem.2
      change tailStart a.2 + r * (sign (tailUp a.2) * 1) ∈ reach (tailUp b.2) (tailStart b.2)
        at ht
      obtain ⟨i, k⟩ := a
      obtain ⟨j, l⟩ := b
      have hi : i = j := congrArg Prod.fst he
      subst j
      have hj : tailLine k = tailLine l := congrArg Prod.snd he
      fin_cases k <;> fin_cases l <;>
        first | exact hab rfl |
          (norm_num [tailLine, Fin.isValue] at hj; done) |
          (norm_num [tailStart, tailUp, sign, reach] at ht; linarith))
  rw [core_and_tails] at h
  simpa [Tail, Fintype.card_prod, mul_comm] using h

private theorem attained (n : ℕ) : ∃ (c u₁ u₂ : Fin n → ℝ × ℝ) (a b : Fin n → ℝ),
    (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
    1 + 2 * n + 9 * n.choose 2 =
      planeRegionCount (⋃ i, figure (c i) (u₁ i) (u₂ i) (a i) (b i)) := by
  obtain ⟨s, hs, hsimple⟩ := choose_intercepts n
  have hdir (i : Fin n) : arm i 0 ≠ 0 ∧ arm i 1 ≠ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 := by
    refine ⟨?_, ?_, one_pos, by norm_num⟩ <;> intro h <;> have he := congrArg Prod.snd h <;>
      norm_num [arm] at he
  refine ⟨tip s, fun i => arm i 0, fun i => arm i 1, fun _ => 1, fun _ => 3, hdir, ?_⟩
  have hupper := all_figures_bound (tip s) (fun i => arm i 0) (fun i => arm i 1) (fun _ => 1)
    (fun _ => 3) hdir
  have hlower := (full_lower hs hsimple).trans (tails_bound hs)
  have doubleChoose (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]; nlinarith
  have harith : 1 + n * 3 + (n * 3).choose 2 = (1 + 2 * n + 9 * n.choose 2) + 4 * n := by
    nlinarith [doubleChoose n, doubleChoose (n * 3)]
  rw [harith, Nat.cast_add] at hlower
  have h := (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 hlower
  rw [core_eq_figures] at h
  simpa only [planeRegionCount, regions, Set.ncard, ENat.toNat_natCast] using
    congrArg ENat.toNat (le_antisymm h hupper)

end MetaMathlibExt.LongLeggedA

namespace MetaMathlibExt

open LongLeggedA isGreatest_planeRegionCount_threeArmedV in
/-- **Maximum region count for long-legged A's.** For a tip $c \in \mathbb{R}^2$, nonzero vectors
$u_1, u_2 \in \mathbb{R}^2$ and reals $a, b > 0$, the long-legged A is the union of the rays
$\{c + s u_1 : s \ge 0\}$ and $\{c + s u_2 : s \ge 0\}$ and the crossbar segment
$[c + a u_1, c + b u_2]$. For every natural number $n$, the largest number of regions into which
the union of $n$ long-legged A's can divide the plane is $(9n^2 - 5n + 2)/2$.

Source: David O. H. Cutler, Jonas Karlsson and Neil J. A. Sloane, *Cutting a Pancake with an
Exotic Knife*, Journal of Integer Sequences 29 (2026), Article 26.4.5, Theorem 1
(`jis-2026-26.4.5-thm-1`), with the definition in the section *The long-legged A*. -/
public theorem isGreatest_planeRegionCount_longLeggedA (n : ℕ) :
    IsGreatest {N : ℕ | ∃ (c u₁ u₂ : Fin n → ℝ × ℝ) (a b : Fin n → ℝ),
      (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
        N = planeRegionCount (⋃ i, ((fun s : ℝ => c i + s • u₁ i) '' Set.Ici 0 ∪
          (fun s : ℝ => c i + s • u₂ i) '' Set.Ici 0 ∪
          segment ℝ (c i + a i • u₁ i) (c i + b i • u₂ i)))}
      ((9 * n ^ 2 - 5 * n + 2) / 2) := by
  rw [← max_count_nat]
  constructor
  · exact attained n
  · rintro N ⟨c, u₁, u₂, a, b, h, rfl⟩
    have hb := all_figures_bound c u₁ u₂ a b h
    have hf := Set.encard_lt_top_iff.1 (hb.trans_lt (ENat.natCast_lt_top _))
    rw [← hf.cast_ncard_eq, Nat.cast_le] at hb
    exact hb

end MetaMathlibExt
