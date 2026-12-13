/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-term progressions of rational squares

## References

* Keith Conrad, [*Arithmetic progressions of three squares*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/3squarearithprog.pdf),
  24 June 2019 version, §3, Theorem 3.1 and formulas (3.5)–(3.6), pp. 3–4;
  Corollary 3.3, pp. 4–5.
-/

namespace Rat

@[expose] public section

private def parameters (a b c : ℚ) : ℚ × ℚ :=
  ((c - b) / (a - b), (2 * b - a - c) / (a - b) ^ 2)

private def progression (m k : ℚ) : ℚ × ℚ × ℚ :=
  ((m ^ 2 - 2 * m - 1) / (2 * k), (m ^ 2 + 1) / (2 * k), (-m ^ 2 - 2 * m + 1) / (2 * k))

private theorem progression_denoms {a b c n : ℚ} (hn : n ≠ 0)
    (hab : b ^ 2 - a ^ 2 = n) (hbc : c ^ 2 - b ^ 2 = n) :
    a - b ≠ 0 ∧ 2 * b - a - c ≠ 0 := by
  have hd : a - b ≠ 0 := by rintro h; rw [sub_eq_zero.mp h, sub_self] at hab; exact hn hab.symm
  refine ⟨hd, fun h ↦ hd ?_⟩
  have hc : c = 2 * b - a := by linarith
  rw [hc] at hbc
  nlinarith [sq_nonneg (a - b)]

private theorem parameters_spec {a b c n : ℚ} (hn : n ≠ 0)
    (hab : b ^ 2 - a ^ 2 = n) (hbc : c ^ 2 - b ^ 2 = n) :
    let (m, k) := parameters a b c
    n * k ^ 2 = m ^ 3 - m ∧ k ≠ 0 := by
  obtain ⟨hd, hs⟩ := progression_denoms hn hab hbc
  dsimp [parameters]
  refine ⟨?_, div_ne_zero hs (pow_ne_zero _ hd)⟩
  field_simp [hd]
  grind

private theorem progression_spec {m k n : ℚ} (he : n * k ^ 2 = m ^ 3 - m) (hk : k ≠ 0) :
    let (a, b, c) := progression m k
    b ^ 2 - a ^ 2 = n ∧ c ^ 2 - b ^ 2 = n := by
  dsimp [progression]
  constructor <;> field_simp <;> grind

private theorem progression_parameters {a b c n : ℚ} (hn : n ≠ 0)
    (hab : b ^ 2 - a ^ 2 = n) (hbc : c ^ 2 - b ^ 2 = n) :
    progression (parameters a b c).1 (parameters a b c).2 = (a, b, c) := by
  obtain ⟨hd, hs⟩ := progression_denoms hn hab hbc
  ext <;> dsimp [progression, parameters] <;> field_simp [hd, hs] <;> grind

private theorem parameters_progression {m k n : ℚ} (hn : n ≠ 0) (he : n * k ^ 2 = m ^ 3 - m)
    (hk : k ≠ 0) :
    let (a, b, c) := progression m k
    parameters a b c = (m, k) := by
  have hm : m + 1 ≠ 0 := by
    intro h
    have : m = -1 := by linarith
    exact mul_ne_zero hn (pow_ne_zero _ hk) (by rw [he, this]; ring)
  dsimp [progression, parameters]
  have hd : (m ^ 2 - 2 * m - 1) / (2 * k) - (m ^ 2 + 1) / (2 * k) = -(m + 1) / k := by
    field_simp; ring
  rw [hd]
  ext <;> dsimp <;> field_simp <;> ring

/-- **Square progressions and a cubic twist.** For a nonzero rational $n$, signed rational triples
$(a,b,c)$ with $b^2-a^2=c^2-b^2=n$ correspond bijectively to rational pairs $(m,k)$ with
$nk^2=m^3-m$ and $k\ne0$. The forward map is $m=(c-b)/(a-b)$ and
$k=(2b-a-c)/(a-b)^2$.

Source: Keith Conrad, *Arithmetic progressions of three squares*, §3, Theorem 3.1,
equations (3.5)–(3.6), pp. 3–4.
[Author’s PDF](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/3squarearithprog.pdf#page=3). -/
public def squareProgressionEquivCubicTwist {n : ℚ} (hn : n ≠ 0) :
    {t : ℚ × ℚ × ℚ // t.2.1 ^ 2 - t.1 ^ 2 = n ∧ t.2.2 ^ 2 - t.2.1 ^ 2 = n} ≃
      {p : ℚ × ℚ // n * p.2 ^ 2 = p.1 ^ 3 - p.1 ∧ p.2 ≠ 0} where
  toFun := fun ⟨⟨a, b, c⟩, hab, hbc⟩ ↦
    ⟨((c - b) / (a - b), (2 * b - a - c) / (a - b) ^ 2), by
      as_aux_lemma => exact parameters_spec hn hab hbc⟩
  invFun := fun ⟨⟨m, k⟩, he, hk⟩ ↦
    ⟨((m ^ 2 - 2 * m - 1) / (2 * k), (m ^ 2 + 1) / (2 * k), (-m ^ 2 - 2 * m + 1) / (2 * k)), by
      as_aux_lemma => exact progression_spec he hk⟩
  left_inv t := by as_aux_lemma => exact Subtype.ext (progression_parameters hn t.prop.1 t.prop.2)
  right_inv p := by as_aux_lemma => exact Subtype.ext (parameters_progression hn p.prop.1 p.prop.2)

/-- **Square progressions and the congruent-number curve.** For a nonzero rational $n$, signed
rational triples $(a,b,c)$ with $b^2-a^2=c^2-b^2=n$ correspond bijectively to rational points
$(x,y)$ on $y^2=x^3-n^2x$ with $y\ne0$.

Source: Keith Conrad, *Arithmetic progressions of three squares*, §3, Corollary 3.3, pp. 4–5.
[Author’s PDF](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/3squarearithprog.pdf#page=4). -/
public def squareProgressionEquivCongruentNumberCurve {n : ℚ} (hn : n ≠ 0) :
    {t : ℚ × ℚ × ℚ // t.2.1 ^ 2 - t.1 ^ 2 = n ∧ t.2.2 ^ 2 - t.2.1 ^ 2 = n} ≃
      {p : ℚ × ℚ // p.2 ^ 2 = p.1 ^ 3 - n ^ 2 * p.1 ∧ p.2 ≠ 0} :=
  (squareProgressionEquivCubicTwist hn).trans {
    toFun := fun ⟨⟨m, k⟩, he, hk⟩ ↦ ⟨(n * m, n ^ 2 * k), by
      refine ⟨?_, mul_ne_zero (pow_ne_zero _ hn) hk⟩
      dsimp at he ⊢; linear_combination n ^ 3 * he⟩
    invFun := fun ⟨⟨x, y⟩, he, hy⟩ ↦ ⟨(x / n, y / n ^ 2), by
      refine ⟨?_, div_ne_zero hy (pow_ne_zero _ hn)⟩
      dsimp at he ⊢; field_simp; grind⟩
    left_inv := by rintro ⟨⟨m, k⟩, h⟩; apply Subtype.ext; simp [hn]
    right_inv := by rintro ⟨⟨x, y⟩, h⟩; apply Subtype.ext; ext <;> dsimp <;> field_simp
  }

end

end Rat
