/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Worst undetected usage under one cyclic meter audit -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CircularMeterAudit
open Finset

/-- **Expected gain from one uninterrupted run.** For any $p : \mathbb N \to \mathbb R$ and
$i, d \in \mathbb N$, the gain is $d\,(1 - \sum_{j<d} p_{i+j})$. When $p$ is the $N$-periodic
extension of the law of a single audit slot on $N$ billing slots (nonnegative, with
$\sum_{j<N} p_j = 1$) and $d \le N$, this is the expected gain of a user who uses the slots
$i, \dots, i+d-1$ and keeps $d$ units if the audit misses all of them, nothing otherwise.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
randomized choices. The inspection and contiguous usage payoffs are defined here. -/
def gain (p : ℕ → ℝ) (i d : ℕ) := (d : ℝ) * (1-∑ j ∈ range d, p (i + j))

/-- **An odd billing cycle pins every audit probability; even cycles allow local slack.**
Let $m≥2$ and draw one audit before the user selects its run, without disclosing
the draw. On $2m$ slots the smallest worst gain is $m/2$. A periodic probability
law attains it exactly when every half-cycle has mass one half and every slot
probability lies between $1/(2(m+1))$ and $1/(2(m-1))$. On $2m+1$ slots the
minimum is $m(m+1)/(2m+1)$, and only the uniform law attains it. The comparisons
include every start and every integer length from zero to the full cycle.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies mixed play.
The parity distinction and characterization of all optimal audit laws are derived here. -/
theorem audits (m : ℕ) (many : 2 ≤ m) :
    let A := fun (p : ℕ → ℝ) i d => ∑ j ∈ range d, p (i + j)
    let law := fun N (p : ℕ → ℝ) => (∀ i, 0≤p i ∧ p (i + N)=p i) ∧ ∀ i, A p i N=1
    let safe := fun N p (b : ℝ) => law N p ∧ ∀ i d, d≤N → gain p i d≤b
    let E : ℝ := m / 2; let O : ℝ := m * (m + 1) / (2 * m + 1)
    IsLeast {b | ∃ p, safe (2 * m) p b} E ∧ IsLeast {b | ∃ p, safe (2 * m + 1) p b} O ∧
      (∀ p, law (2 * m) p → (safe (2 * m) p E ↔ ∀ i, A p i m=1 / 2 ∧
        1 / (2 * ((m : ℝ) + 1))≤p i ∧ p i≤1 / (2 * ((m : ℝ) - 1)))) ∧
      ∀ p, law (2 * m + 1) p → (safe (2 * m + 1) p O ↔ ∀ i, p i=1 / (2 * m + 1)) := by
  intro A law safe E O
  have mp : (1 : ℝ)<m := by exact_mod_cast many
  have pos : 0<(m : ℝ) := by linarith
  have den : 0<2 * (m : ℝ) + 1 := by linarith
  have id : O * (2 * m + 1)=m * (m + 1) := div_mul_cancel₀ _ den.ne'
  have join p i a b : A p i (a + b)=A p i a + A p (i + a) b := by
    dsimp [A]; rw [sum_range_add]; simp only [Nat.add_assoc]
  have last p i a : A p i (a + 1)=A p i a + p (i + a) := by simp [A, sum_range_succ]
  have first p i a : A p i (a + 1)=p i + A p (i + 1) a := by
    rw [show a + 1=1 + a by omega, join]; simp [A]
  have bill p i d : gain p i d=d * (1 - A p i d) := rfl
  have uniform N (nz : 0<N) : law N (fun _ => 1 / (N : ℝ)) := by
    have v : 0<(N : ℝ) := by exact_mod_cast nz
    refine ⟨fun i => ⟨by positivity, rfl⟩, ?_⟩; intro i; dsimp [A]; simp; field_simp
  have evenLaw : safe (2 * m) (fun _ => 1 / (2 * (m : ℝ))) E := by
    constructor
    · simpa using uniform (2 * m) (by omega)
    · intro i d _; dsimp [gain, E]; simp only [sum_const, card_range, nsmul_eq_mul]
      field_simp; nlinarith only [sq_nonneg ((d : ℝ) - m)]
  have oddLaw : safe (2 * m + 1) (fun _ => 1 / (2 * (m : ℝ) + 1)) O := by
    constructor
    · simpa using uniform (2 * m + 1) (by omega)
    · intro i d _; dsimp [gain, O]; simp only [sum_const, card_range, nsmul_eq_mul]; field_simp
      rcases le_or_gt d m with l|g
      · have le : (d : ℝ)≤m := by exact_mod_cast l
        nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0≤(m : ℝ) + 1 - d by linarith)]
      · have le : (m : ℝ) + 1≤d := by exact_mod_cast Nat.succ_le_of_lt g
        nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0≤(d : ℝ) - m by linarith)]
  have parts N p (l : law N p) i a b (sz : a + b=N) : A p i a + A p (i + a) b=1 := by
    rw [← join, sz, l.2]
  have ec p b (h : safe (2 * m) p b) i : m * (1 - A p i m)≤b ∧ m * A p i m≤b := by
    have l := h.2 i m (by omega); have r := h.2 (i + m) m (by omega)
    rw [bill] at l r; have s := parts _ _ h.1 i m m (by omega)
    exact ⟨l, by nlinarith only [r, congrArg (fun t : ℝ => m * t) s]⟩
  have oc p b (h : safe (2 * m + 1) p b) i : m * (1 - A p i m)≤b ∧ (m + 1) * A p i m≤b := by
    have l := h.2 i m (by omega); have r := h.2 (i + m) (m + 1) (by omega)
    rw [bill] at l r; push_cast at r; have s := parts _ _ h.1 i m (m + 1) (by omega)
    exact ⟨l, by nlinarith only [r, s, congrArg (fun t : ℝ => m * t) s]⟩
  refine ⟨⟨⟨_, evenLaw⟩, ?_⟩,⟨⟨_, oddLaw⟩, ?_⟩, ?_, ?_⟩
  · rintro b ⟨p, h⟩; have e := ec p b h 0; dsimp [E]; linarith only [e.1, e.2]
  · rintro b ⟨p, h⟩; obtain ⟨u, v⟩ := oc p b h 0; apply (div_le_iff₀ den).2
    nlinarith only [mul_le_mul_of_nonneg_left u (show 0≤(m : ℝ) + 1 by linarith),
      mul_le_mul_of_nonneg_left v pos.le]
  · intro p valid; constructor
    · intro ok; have half i : A p i m=1 / 2 := by
        obtain ⟨l, r⟩ := ec _ _ ok i; dsimp [E] at l r
        apply mul_left_cancel₀ pos.ne'; linarith only [l, r]
      intro i; refine ⟨half i, ?_, ?_⟩
      · have v := ok.2 i (m + 1) (by omega); rw [bill, first, half] at v; push_cast at v
        apply (div_le_iff₀ (by linarith : 0<2 * ((m : ℝ) + 1))).2
        dsimp [E] at v; nlinarith only [v]
      · have v := ok.2 (i + 1) (m - 1) (by omega)
        have s := first p i (m - 1); rw [show m - 1 + 1=m by omega, half] at s
        rw [bill] at v; rw [Nat.cast_sub (by omega : 1≤m)] at v; dsimp [E] at v
        apply (le_div_iff₀ (by linarith : 0<2 * ((m : ℝ) - 1))).2
        push_cast at v; nlinarith only [v, s, congrArg (fun t : ℝ => m * t) s]
    · intro h; refine ⟨valid, ?_⟩; intro i d _; rw [bill]; dsimp [E]
      rcases le_or_gt d m with low|high
      · have z := join p i d (m - d); rw [Nat.add_sub_of_le low, (h i).1] at z
        have upper := sum_le_sum (s := range (m - d)) fun j _ => (h (i + d + j)).2.2
        rw [sum_const, card_range, nsmul_eq_mul] at upper
        change A p (i + d) (m - d)≤_ at upper; rw [Nat.cast_sub low] at upper
        have u := (le_div_iff₀ (by linarith : 0<2 * ((m : ℝ) - 1))).mp
          (show A p (i + d) (m - d)≤((m : ℝ) - d) / (2 * (m - 1)) by
            simpa only [div_eq_mul_inv, one_mul] using upper)
        rcases lt_or_eq_of_le low with lt|eq
        · have le : (d : ℝ)≤m - 1 := by
            have up : (d : ℝ) + 1≤m := by exact_mod_cast Nat.succ_le_of_lt lt
            linarith only [up]
          by_contra! bad
          nlinarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg d),
            mul_lt_mul_of_pos_right bad (show 0<2 * ((m : ℝ) - 1) by linarith),
            mul_nonneg (show 0≤(m : ℝ) - d by linarith) (show 0≤(m : ℝ) - 1 - d by linarith),
            congrArg (fun x : ℝ => 2 * (m - 1) * d * x) z]
        · subst d; rw [(h i).1]; ring_nf; rfl
      · have z := join p i m (d - m); rw [Nat.add_sub_of_le high.le, (h i).1] at z
        have lower := sum_le_sum (s := range (d - m)) fun j _ => (h (i + m + j)).2.1
        rw [sum_const, card_range, nsmul_eq_mul] at lower
        change _≤A p (i + m) (d - m) at lower; rw [Nat.cast_sub high.le] at lower
        have l := (div_le_iff₀ (by linarith : 0<2 * ((m : ℝ) + 1))).mp
          (show ((d : ℝ) - m) / (2 * (m + 1))≤A p (i + m) (d - m) by
            simpa only [div_eq_mul_inv, one_mul] using lower)
        have ge : (m : ℝ) + 1≤d := by exact_mod_cast Nat.succ_le_of_lt high
        by_contra! bad; nlinarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg d),
          mul_lt_mul_of_pos_right bad (show 0<2 * ((m : ℝ) + 1) by linarith),
          mul_nonneg (show 0≤(d : ℝ) - m by linarith) (show 0≤(d : ℝ) - m - 1 by linarith),
          congrArg (fun x : ℝ => 2 * (m + 1) * d * x) z]
  · intro p valid; constructor
    · intro h; have equal i : (m : ℝ) * (2 * m + 1) * A p i m=m * m := by
        obtain ⟨u, v⟩ := oc p O h i; nlinarith only [id,
          mul_le_mul_of_nonneg_right u den.le, mul_le_mul_of_nonneg_right v den.le,
          mul_le_mul_of_nonneg_right v pos.le,
          mul_le_mul_of_nonneg_right u (show 0≤(m : ℝ) + 1 by linarith)]
      have periodic i : p (i + m)=p i := by
        have eq : A p i m=A p (i + 1) m := by
          apply mul_left_cancel₀ (mul_pos pos den).ne'; rw [equal, equal]
        linarith only [first p i m, last p i m, eq]
      have same i : p (i + 1)=p i := by
        have z := periodic (i + 1 + m); have q := periodic (i + 1)
        rw [show i + 1 + m + m=i + (2 * m + 1) by omega, (valid.1 i).2] at z; linarith
      have flat i : p i=p 0 := by induction i with | zero => rfl | succ i ih => rw [same, ih]
      intro i; have mass := valid.2 0; dsimp [A] at mass; simp only [flat] at mass
      rw [sum_const, card_range, nsmul_eq_mul] at mass; push_cast at mass
      rw [flat]; exact (eq_div_iff den.ne').2 (by nlinarith only [mass])
    · intro h; have same : p=fun _ => 1 / (2 * (m : ℝ) + 1) := funext h; rwa [same]

end MathlibExt.GameTheory.CircularMeterAudit
