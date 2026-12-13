/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Deficits and the tilt of rebates on agreement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TruthfulCompromiseBudget

/-- **Total receipts from compromise charges that balance at agreement.** For two
ideal reports $x,y$ on the unit interval, take the truthful quadratic compromise
charges as given: each pays $k(x-y)²$ plus an offset depending only on the other
report. Require zero total charge when the reports agree. Then the two offsets
have opposite signs at each common report, leaving one unrestricted real function
$F$. The net intake is the following expression; a negative amount is a deficit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a choice
with unilateral alternatives. The class of settlement charges is specified here. -/
def intake (k : ℝ) (F : ℝ → ℝ) (x y : ℝ) := 2 * k * (x - y) ^ 2 + F y - F x

/-- **A small deficit permits a sharp square-root tilt with rigidity at intermediate reports.**
For positive quadratic charge coefficient $k$ and positive integer $n$, allow a
deficit at every pair of reports of at most $2k/n²$. The greatest attainable rise
$F(1)-F(0)$ is $4k/n$, attained by a linear offset. Every offset attaining it must
rise by exactly $4k/n²$ on each successive step of the grid of mesh $1/n$; no
continuity or monotonicity is imposed. If *no* deficit is permitted the offset is
constant on the entire unit interval, not merely at the endpoints.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, states the
unilateral comparison. The variation bound and rigidity of optimal offsets are proved here. -/
theorem tilt (k : ℝ) (positive : 0 < k) (n : ℕ) (many : 0 < n) :
    let N := (n : ℝ); let E := 2 * k / N ^ 2; let G := 4 * k / N; let I := Set.Icc (0 : ℝ) 1
    let safe := fun (F : ℝ → ℝ) e => ∀ x ∈ I,∀ y ∈ I,-e ≤ intake k F x y
    IsGreatest {v | ∃ F, safe F E ∧ v=F 1 - F 0} G ∧
      (∀ F, safe F E → F 1 - F 0=G → ∀ j≤n, F ((j : ℝ) / N) - F 0=(j : ℝ) * G / N) ∧
      ∀ F, safe F 0 ↔ ∀ x ∈ I, F x=F 0 := by
  intro N E G I safe; have np : 0<N := by change (0 : ℝ)<(n : ℝ); exact_mod_cast many
  let atJ := fun j : ℕ => (j : ℝ) / N
  have grid j (hj : j≤n) : atJ j ∈ I := ⟨div_nonneg (by positivity) np.le, by
    apply (div_le_iff₀ np).2; change (j : ℝ)≤1 * (n : ℝ)
    simpa using (Nat.cast_le.mpr hj : (j : ℝ)≤n)⟩
  have start : atJ 0=0 := by simp [atJ]
  have last : atJ n=1 := div_self np.ne'
  have jump j : atJ (j + 1) - atJ j=1 / N := by dsimp [atJ]; push_cast; ring
  have size : E + 2 * k * (1 / N) ^ 2=G / N := by dsimp [E, G]; ring
  have step F (ok : safe F E) j (hj : j<n) : F (atJ (j + 1)) - F (atJ j)≤G / N := by
    have h := ok _ (grid _ (Nat.succ_le_of_lt hj)) _ (grid _ hj.le); dsimp [intake] at h
    rw [jump] at h; linarith only [h, size]
  have path F (ok : safe F E) l m (hm : l + m≤n) :
      F (atJ (l + m)) - F (atJ l)≤(m : ℝ) * (G / N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := ih (by omega); have t := step _ ok (l + m) (by omega)
      rw [Nat.add_succ]; push_cast; linarith only [h, t]
  have full F (ok : safe F E) : F 1 - F 0≤G := by
    have h := path _ ok 0 n (by omega); rw [Nat.zero_add, start, last] at h
    change _≤N * (G / N) at h; rwa [show N * (G / N)=G by field_simp] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun x => G * x, ?_, by ring⟩; intro x _ y _
    have gap : intake k (fun x => G * x) x y + E=2 * k * (x - y - 1 / N) ^ 2 := by
      dsimp [intake, E, G]; ring
    nlinarith only [gap, mul_nonneg positive.le (sq_nonneg (x - y - 1 / N))]
  · rintro v ⟨F, ok, rfl⟩; exact full _ ok
  · intro F ok hit j hj; have lo := path F ok 0 j (by omega)
    have hi := path F ok j (n - j) (by omega); rw [Nat.add_sub_of_le hj, last] at hi
    rw [Nat.cast_sub hj] at hi; rw [Nat.zero_add, start] at lo
    change _≤(N - (j : ℝ)) * (G / N) at hi
    have v : N * (G / N)=G := by field_simp
    change F (atJ j) - F 0=_; rw [mul_div_assoc]; rw [sub_mul, v] at hi; linarith only [lo, hi, hit]
  · intro F; constructor
    · intro ok x hx; have flat a (ha : a ∈ I) b (hb : b ∈ I) : F a≤F b := by
        by_contra! rev; obtain ⟨m, hm⟩ := exists_nat_gt (2 * k * (a - b) ^ 2 / (F a - F b) + 1)
        have dp : 0<(m : ℝ) := by
          have z := div_nonneg (mul_nonneg (by positivity : 0≤2 * k) (sq_nonneg (a - b)))
            (sub_nonneg.mpr rev.le); linarith
        let t := (a - b) / (m : ℝ); have eq : t * (m : ℝ)=a - b := div_mul_cancel₀ _ dp.ne'
        have pos j (le : j≤m) : b + (j : ℝ) * t ∈ I := by
          have bounds : (j : ℝ)≤m := by exact_mod_cast le
          have j0 := Nat.cast_nonneg (α := ℝ) j
          rcases le_total 0 t with h | h
          · exact ⟨by nlinarith [hb.1, mul_nonneg j0 h], by
              nlinarith only [ha.2, eq, mul_nonneg (sub_nonneg.mpr bounds) h]⟩
          · have v := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bounds) h
            exact ⟨by nlinarith only [ha.1, eq, v],
              by nlinarith only [hb.2, mul_nonpos_of_nonneg_of_nonpos j0 h]⟩
        have cum j (le : j≤m) : F (b + (j : ℝ) * t) - F b≤(j : ℝ) * (2 * k * t ^ 2) := by
          induction j with
          | zero => simp
          | succ j ih =>
            have r := ok _ (pos _ le) _ (pos j (by omega)); dsimp only [intake] at r
            have z := ih (by omega); push_cast at r ⊢
            rw [show b + ((j : ℝ) + 1) * t - (b + (j : ℝ) * t)=t by ring] at r
            linarith only [r, z]
        have last' := cum m le_rfl; rw [show b + (m : ℝ) * t=a by linarith only [eq]] at last'
        have h := mul_le_mul_of_nonneg_right last' dp.le
        have top : 2 * k * (a - b) ^ 2<(m : ℝ) * (F a - F b) :=
          (div_lt_iff₀ (sub_pos.mpr rev)).1 (by linarith)
        rw [← eq] at top; nlinarith only [top, h]
      have z : (0 : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩
      exact le_antisymm (flat _ hx _ z) (flat _ z _ hx)
    · intro same x hx y hy; dsimp [intake]; rw [same _ hx, same _ hy]
      nlinarith only [mul_nonneg positive.le (sq_nonneg (x - y))]

end MathlibExt.GameTheory.TruthfulCompromiseBudget
