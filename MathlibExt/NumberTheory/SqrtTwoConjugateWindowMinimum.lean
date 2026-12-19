/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# The conjugate window in the quadratic integers of radicand two

## References

* J. S. Milne, *Algebraic Number Theory*, Chapter 4.
-/

namespace Zsqrtd
private abbrev R :=
  Zsqrtd 2

private noncomputable abbrev posEmb : R →+* ℝ :=
  toReal (by decide)

private noncomputable abbrev negEmb : R →+* ℝ :=
  posEmb.comp (starRingEnd R)

private def unitTwo : Rˣ :=
  ⟨⟨1, 1⟩, ⟨-1, 1⟩, by decide, by decide⟩

private noncomputable abbrev lam : ℝ :=
  1 + Real.sqrt 2

private lemma es (a b : ℤ) :
    posEmb ⟨a, b⟩ = (a : ℝ) + b * Real.sqrt 2 ∧
      negEmb ⟨a, b⟩ = (a : ℝ) - b * Real.sqrt 2 := by
  constructor
  · change (a : ℝ) + (b : ℝ) * Real.sqrt ((2 : ℤ) : ℝ) = _; norm_num
  · change (a : ℝ) + ((-b : ℤ) : ℝ) * Real.sqrt ((2 : ℤ) : ℝ) = _; push_cast; ring

private lemma baseBox (x : R) (h : |posEmb x| ≤ 1) (h' : |negEmb x| < lam) :
    x = 0 ∨ x = 1 ∨ x = -1 := by
  obtain ⟨a, b⟩ := x; rw [(es a b).1, abs_le] at h; rw [(es a b).2, abs_lt] at h'
  dsimp [lam] at h'
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have spos := Real.sqrt_nonneg 2
  have lo : 1 < Real.sqrt 2 := by nlinarith
  have hi : Real.sqrt 2 < 2 := by nlinarith
  obtain ⟨hlo, hhi⟩ := h; obtain ⟨gl, gu⟩ := h'
  have aa : -2 < (a : ℝ) ∧ (a : ℝ) < 2 := by constructor <;> linarith
  have bb : -2 < (b : ℝ) ∧ (b : ℝ) < 2 := by
    constructor
    · by_contra! hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show (b : ℝ) + 2 ≤ 0 by linarith) spos]
    · by_contra! hc; nlinarith [mul_nonneg (show 0 ≤ (b : ℝ) - 2 by linarith) spos]
  have ai : -2 < a ∧ a < 2 := by exact_mod_cast aa
  have bi : -2 < b ∧ b < 2 := by exact_mod_cast bb
  obtain ⟨al, au⟩ := ai; obtain ⟨bl, bu⟩ := bi
  interval_cases a <;> interval_cases b <;>
    first
    |
      (solve
        | decide)
    | (exfalso; norm_num at *)
  all_goals linarith

private lemma images (k : ℤ) :
    posEmb ((unitTwo ^ k).val) = lam ^ k ∧ |negEmb ((unitTwo ^ k).val)| = lam ^ (-k) := by
  have rule (f : R →+* ℝ) : f ((unitTwo ^ k).val) = (f unitTwo.val) ^ k := by
    have e := map_zpow (Units.map f.toMonoidHom) unitTwo k
    exact (congrArg Units.val e).trans (Units.val_zpow_eq_zpow_val ..)
  have ep : posEmb unitTwo.val = lam := by
    rw [show unitTwo.val = (⟨1, 1⟩ : R) from rfl, (es 1 1).1]; norm_num [lam]
  have en : negEmb unitTwo.val = 1 - Real.sqrt 2 := by simpa [unitTwo] using (es 1 1).2
  have absn : |1 - Real.sqrt 2| = lam⁻¹ := by
    have s := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); have pos := Real.sqrt_nonneg 2
    rw [abs_of_neg (by nlinarith), ← one_div]
    apply (eq_div_iff (show lam ≠ 0 by dsimp [lam]; positivity)).mpr; dsimp [lam]
    nlinarith
  rw [rule, rule, ep, en, abs_zpow, absn, inv_zpow, zpow_neg]; exact ⟨rfl, rfl⟩

/-- **The least absolute value in a bounded conjugate window.**
Let $\varepsilon=1+\sqrt2$ and write $\alpha'$ for the conjugate of $\alpha\in\mathbb Z[\sqrt2]$. If
$\varepsilon^k\le B<\varepsilon^{k+1}$ with $k\in\mathbb Z$, then the least value of $|\alpha|$ over
nonzero $\alpha$ with $|\alpha'|\le B$ is $\varepsilon^{-k}$, attained exactly at
$\alpha=\pm\varepsilon^{-k}$. In particular the one-dimensional image is not discrete.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Nonexample 4.13, p. 73. The sharp window and its equality cases are derived here.
-/
public theorem sqrt_two_conjugate_window_exact_minimum (T : ℝ) (hT : 0 < T) :
    let L := 1 + Real.sqrt 2
    let ι := Zsqrtd.toReal (d := 2) (by decide)
    let S := {x : Zsqrtd 2 | x ≠ 0 ∧ |ι (star x)| ≤ T}
    ∃ k : ℤ,
      L ^ k ≤ T ∧
        T < L ^ (k + 1) ∧
          IsLeast ((fun x => |ι x|) '' S) (L ^ (-k)) ∧
            ∃ v : Zsqrtd 2,
              ι v = L ^ (-k) ∧
                v ∈ S ∧ -v ∈ S ∧ v ≠ -v ∧ ∀ x ∈ S, |ι x| = L ^ (-k) ↔ x = v ∨ x = -v := by
  intro L ι S
  have hl : 1 < lam := by
    dsimp [lam]
    linarith [Real.sqrt_pos.mpr (by norm_num : 0 < (2 : ℝ))]
  obtain ⟨k, low, high⟩ := exists_mem_Ico_zpow hT hl
  have hk : 0 < lam ^ k := zpow_pos (by linarith) _
  have hn : 0 < lam ^ (-k) := zpow_pos (by linarith) _
  let v := (unitTwo ^ (-k)).val
  have vS : v ∈ S :=
    ⟨(unitTwo ^ (-k)).ne_zero, by
      change |negEmb ((unitTwo ^ (-k)).val)| ≤ T
      rw [(images (-k)).2, neg_neg]; exact low⟩
  have posv : posEmb v = lam ^ (-k) := (images _).1
  have lb (x : R) (hx : x ∈ S) : lam ^ (-k) ≤ |posEmb x| := by
    by_contra! h; let y := (unitTwo ^ k).val * x
    have h₁ : |posEmb y| < 1 := by
      change |posEmb (_ * _)| < 1
      rw [map_mul, abs_mul, (images k).1, abs_of_pos hk]
      convert mul_lt_mul_of_pos_left h hk using 1; rw [zpow_neg, mul_inv_cancel₀ hk.ne']
    have h₂ : |negEmb y| < lam := by
      change |negEmb (_ * _)| < lam; rw [map_mul, abs_mul, (images k).2]
      have ht := mul_lt_mul_of_pos_left (lt_of_le_of_lt hx.2 high) hn
      have H : lam ^ (-k) * lam ^ (k + 1) = lam := by
        rw [zpow_add_one₀ (by linarith : lam ≠ 0), ← mul_assoc, zpow_neg,
          inv_mul_cancel₀ hk.ne', one_mul]
      exact ht.trans_eq H
    rcases baseBox y h₁.le h₂ with e | e | e
    · exact
        hx.1
          ((unitTwo ^ k).isUnit.mul_right_inj.mp
            (by simpa [y] using e : (unitTwo ^ k).val * x = (unitTwo ^ k).val * 0))
    · rw [e, map_one, abs_one] at h₁; exact lt_irrefl _ h₁
    · rw [e, map_neg, map_one, abs_neg, abs_one] at h₁; exact lt_irrefl _ h₁
  refine
    ⟨k, low, high, ⟨⟨v, vS, by change |posEmb v| = _; rw [posv, abs_of_pos hn]⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact lb x hx
  · have inj : Function.Injective posEmb :=
      Zsqrtd.toReal_injective _
        (by
          intro n h
          have h4 := congrArg (fun x : ℤ => (x : ZMod 4)) h
          push_cast at h4
          exact (by decide +kernel : ∀ z : ZMod 4, 2 ≠ z * z) _ h4)
    have negv : -v ∈ S :=
      ⟨neg_ne_zero.mpr vS.1, by
        change |negEmb (-v)| ≤ T; rw [map_neg, abs_neg]
        exact vS.2⟩
    have distinct : v ≠ -v := by
      intro e; have q := congrArg posEmb e
      rw [map_neg, posv] at q; linarith
    refine ⟨v, posv, vS, negv, distinct, ?_⟩
    intro x _; change |posEmb x| = _ ↔ _; rw [abs_eq hn.le]; constructor
    · rintro (h | h)
      · exact Or.inl (inj (h.trans posv.symm))
      · exact Or.inr (inj (by rw [map_neg, posv, h]))
    · rintro (rfl | rfl)
      · exact Or.inl posv
      · exact Or.inr (by rw [map_neg, posv])


end Zsqrtd
