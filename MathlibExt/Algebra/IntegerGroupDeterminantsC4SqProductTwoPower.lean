/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqSums
public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFour
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.CirculantDetFourParityValuations

/-!
# Powers of two in the circulant determinant product on `C₄ × C₄`

For the sums `b` and alternating sums `c` of an integer-valued function on `C₄ × C₄`,
the product `D₄(b) D₄(c)` has a specified exact power of two or a higher divisibility bound
when the entries of `b` are all even, all odd, alternating in parity, or have both
opposite-pair sums odd. In each case a congruence on each vector determines which bound applies.
For all-odd or alternating entries, if the determinant product is exactly divisible by
`2^11`, the combined sum of opposite products is `2` modulo `4`; in the alternating
case this also requires the norm product to be exactly divisible by `2^4`.

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for C_4^2*,
  INTEGERS 24 (2024), Article A30, pp. 1–21, Lemmas 15 (pp. 11–12) and 17 (pp. 13–14).
  The proof uses Remark 1 (p. 2), Remark 2 (1) (p. 3), and Lemma 7 (pp. 5–6),
  the last via `circulantDetFour_two_power_cases` in
  `MathlibExt.Algebra.CirculantDetFourParityValuations`. In the alternating case of Lemma 17
we also use Lemma 16 (pp. 12–13), via `c4Sq_norm_beta_gamma_two_power` in
`MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct`.
  https://math.colgate.edu/~integers/y30/y30.pdf
* Yuka Yamaguchi and Naoya Yamaguchi, *Integer group determinants for $C_2^4$*,
  The Ramanujan Journal 62 (2023), pp. 983–995, Remark 3.5 (via Lemma 7's use of Remark 4).
-/

namespace MetaMathlibExt

-- An exact power of two in one case, and a divisibility bound in the other.
private structure TwoPowerCase (d : ℤ) (m n : ℕ) (p : Prop) : Prop where
  exact_pow : p → ∃ t : ℤ, d = 2 ^ m * (2 * t + 1)
  dvd_of_not : ¬ p → (2 : ℤ) ^ n ∣ d

private theorem TwoPowerCase.dvd {d : ℤ} {m n : ℕ} {p : Prop}
    (h : TwoPowerCase d m n p) (hmn : m ≤ n) : (2 : ℤ) ^ m ∣ d := by
  by_cases hp : p
  · obtain ⟨t, ht⟩ := h.exact_pow hp
    exact ⟨2 * t + 1, ht⟩
  · exact (pow_dvd_pow 2 hmn).trans (h.dvd_of_not hp)

private theorem TwoPowerCase.mul {d e : ℤ} {m m' n n' r : ℕ} {p q : Prop}
    (hd : TwoPowerCase d m m' p) (he : TwoPowerCase e n n' q)
    (hm : m ≤ m') (hn : n ≤ n') (hrd : r ≤ m' + n) (hre : r ≤ m + n') :
    TwoPowerCase (d * e) (m + n) r (p ∧ q) := by
  constructor
  · rintro ⟨hp, hq⟩
    obtain ⟨t, ht⟩ := hd.exact_pow hp
    obtain ⟨s, hs⟩ := he.exact_pow hq
    refine ⟨2 * t * s + t + s, ?_⟩
    rw [ht, hs, pow_add]
    ring
  · intro hpq
    by_cases hp : p
    · have hq : ¬ q := fun hq => hpq ⟨hp, hq⟩
      apply (pow_dvd_pow 2 hre).trans
      rw [pow_add]
      exact mul_dvd_mul (hd.dvd hm) (he.dvd_of_not hq)
    · apply (pow_dvd_pow 2 hrd).trans
      rw [pow_add]
      exact mul_dvd_mul (hd.dvd_of_not hp) (he.dvd hn)

private theorem TwoPowerCase.neg {d : ℤ} {m n : ℕ} {p : Prop}
    (h : TwoPowerCase d m n p) : TwoPowerCase (-d) m n p := by
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := h.exact_pow hp
    exact ⟨-t - 1, by rw [ht]; ring⟩
  · intro hp
    exact dvd_neg.mpr (h.dvd_of_not hp)

-- A one-step rotation changes the sign but does not change the power of two.
private theorem circulantDetFour_rotate (w x y z : ℤ) :
    circulantDetFour ![w, x, y, z] = -circulantDetFour ![x, y, z, w] := by
  simp only [circulantDetFour_eq]
  ring

private theorem all_even_case {w x y z : ℤ}
    (hw : w ≡ 0 [ZMOD 2]) (hx : x ≡ 0 [ZMOD 2]) (hy : y ≡ 0 [ZMOD 2])
    (hz : z ≡ 0 [ZMOD 2]) :
    TwoPowerCase (circulantDetFour ![w, x, y, z]) 4 8 (w + x + y + z ≡ 2 [ZMOD 4]) := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp hw.symm
  obtain ⟨l, rfl⟩ := Int.modEq_iff_add_fac.mp hx.symm
  obtain ⟨m, rfl⟩ := Int.modEq_iff_add_fac.mp hy.symm
  obtain ⟨n, rfl⟩ := Int.modEq_iff_add_fac.mp hz.symm
  simp only [zero_add]
  have h := (circulantDetFour_two_power_cases k l m n).1
  constructor
  · intro hs
    exact h.1 (by simp only [Int.ModEq] at hs ⊢; omega)
  · intro hs
    exact h.2 (by simp only [Int.ModEq] at hs ⊢; omega)

private theorem all_odd_case {w x y z : ℤ}
    (hw : w ≡ 1 [ZMOD 2]) (hx : x ≡ 1 [ZMOD 2]) (hy : y ≡ 1 [ZMOD 2])
    (hz : z ≡ 1 [ZMOD 2]) :
    TwoPowerCase (circulantDetFour ![w, x, y, z]) 4 7 (w + x + y + z ≡ 2 [ZMOD 4]) ∧
      (¬ w + x + y + z ≡ 2 [ZMOD 4] →
        ¬ (w + y ≡ 0 [ZMOD 4] ∧ x + z ≡ 0 [ZMOD 4]) →
        2 ^ 9 ∣ circulantDetFour ![w, x, y, z]) := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp hw.symm
  obtain ⟨l, rfl⟩ := Int.modEq_iff_add_fac.mp hx.symm
  obtain ⟨m, rfl⟩ := Int.modEq_iff_add_fac.mp hy.symm
  obtain ⟨n, rfl⟩ := Int.modEq_iff_add_fac.mp hz.symm
  simp only [add_comm (1 : ℤ)]
  have h := (circulantDetFour_two_power_cases k l m n).2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hs
    exact h.1 (by simp only [Int.ModEq] at hs ⊢; omega)
  · intro hs
    by_cases hp : (k + m) * (l + n) ≡ -1 [ZMOD 4]
    · obtain ⟨t, ht⟩ := h.2.1 hp
      exact ⟨2 * t + 1, ht⟩
    · exact (pow_dvd_pow 2 (by decide : 7 ≤ 9)).trans
        (h.2.2 (by simp only [Int.ModEq] at hs ⊢; omega) hp)
  · intro hs hpair
    apply h.2.2 (by simp only [Int.ModEq] at hs ⊢; omega)
    intro hp
    have hodd := hp.of_dvd (by decide : (2 : ℤ) ∣ 4)
    obtain ⟨he, hf⟩ := Int.odd_mul.mp (Int.odd_iff.mpr hodd)
    have he := Int.odd_iff.mp he
    have hf := Int.odd_iff.mp hf
    exact hpair (by simp only [Int.ModEq]; exact ⟨by omega, by omega⟩)

private theorem even_odd_even_odd_case {w x y z : ℤ}
    (hw : w ≡ 0 [ZMOD 2]) (hx : x ≡ 1 [ZMOD 2]) (hy : y ≡ 0 [ZMOD 2])
    (hz : z ≡ 1 [ZMOD 2]) :
    TwoPowerCase (circulantDetFour ![w, x, y, z]) 5 6
      (w - y ≡ 2 [ZMOD 4] ∧ x - z ≡ 2 [ZMOD 4]) ∧
      (¬ (w - y ≡ 2 [ZMOD 4] ∧ x - z ≡ 2 [ZMOD 4]) → ¬ w ≡ y [ZMOD 4] →
        2 ^ 7 ∣ circulantDetFour ![w, x, y, z]) := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp hw.symm
  obtain ⟨l, rfl⟩ := Int.modEq_iff_add_fac.mp hx.symm
  obtain ⟨m, rfl⟩ := Int.modEq_iff_add_fac.mp hy.symm
  obtain ⟨n, rfl⟩ := Int.modEq_iff_add_fac.mp hz.symm
  simp only [zero_add, add_comm (1 : ℤ)]
  have h := (circulantDetFour_two_power_cases k l m n).2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hs
    exact h.1 (by simp only [Int.ModEq] at hs ⊢; omega)
  · intro hs
    by_cases hp : k ≡ m [ZMOD 2] ∧
        ((2 * k + 2 * l + 1) * (2 * m + 2 * n + 1) ≡ 3 [ZMOD 8] ∨
          (2 * k + 2 * l + 1) * (2 * m + 2 * n + 1) ≡ -3 [ZMOD 8])
    · obtain ⟨t, ht⟩ := h.2.1 hp
      exact ⟨2 * t + 1, ht⟩
    · exact (pow_dvd_pow 2 (by decide : 6 ≤ 7)).trans
        (h.2.2 (by simp only [Int.ModEq] at hs ⊢; omega) hp)
  · intro hd he
    apply h.2.2 (by simp only [Int.ModEq] at hd ⊢; omega)
    rintro ⟨hkm, _⟩
    exact he (hkm.mul_left' (c := 2))

private theorem alternating_case {w x y z : ℤ} (h₀₂ : w ≡ y [ZMOD 2])
    (h₁₃ : x ≡ z [ZMOD 2]) (h₀₁ : ¬ w ≡ x [ZMOD 2]) :
    TwoPowerCase (circulantDetFour ![w, x, y, z]) 5 6
      (w - y ≡ 2 [ZMOD 4] ∧ x - z ≡ 2 [ZMOD 4]) ∧
      (¬ (w - y ≡ 2 [ZMOD 4] ∧ x - z ≡ 2 [ZMOD 4]) →
        ¬ ((w ≡ 0 [ZMOD 2] → w ≡ y [ZMOD 4]) ∧ (x ≡ 0 [ZMOD 2] → x ≡ z [ZMOD 4])) →
        2 ^ 7 ∣ circulantDetFour ![w, x, y, z]) := by
  have hres : w ≡ 0 [ZMOD 2] ∨ w ≡ 1 [ZMOD 2] := by simp only [Int.ModEq]; omega
  rcases hres with hw | hw
  · have hx : x ≡ 1 [ZMOD 2] := by simp only [Int.ModEq] at *; omega
    obtain ⟨hcase, hhigh⟩ := even_odd_even_odd_case hw hx (h₀₂.symm.trans hw) (h₁₃.symm.trans hx)
    refine ⟨hcase, fun hd he => hhigh hd (fun hh => he ⟨fun _ => hh, ?_⟩)⟩
    intro hn
    simp only [Int.ModEq] at hx hn
    omega
  · rw [circulantDetFour_rotate]
    have hp : (w - y ≡ 2 [ZMOD 4] ∧ x - z ≡ 2 [ZMOD 4]) ↔
        (x - z ≡ 2 [ZMOD 4] ∧ y - w ≡ 2 [ZMOD 4]) := by
      simp only [Int.ModEq]; omega
    rw [hp]
    have hx : x ≡ 0 [ZMOD 2] := by simp only [Int.ModEq] at *; omega
    obtain ⟨hcase, hhigh⟩ := even_odd_even_odd_case hx (h₀₂.symm.trans hw) (h₁₃.symm.trans hx) hw
    refine ⟨hcase.neg, fun hd he => dvd_neg.mpr (hhigh hd (fun hh => he ⟨?_, fun _ => hh⟩))⟩
    intro hn
    simp only [Int.ModEq] at hw hn
    omega

private theorem even_even_odd_odd_case {w x y z : ℤ}
    (hw : w ≡ 0 [ZMOD 2]) (hx : x ≡ 0 [ZMOD 2]) (hy : y ≡ 1 [ZMOD 2])
    (hz : z ≡ 1 [ZMOD 2]) :
    TwoPowerCase (circulantDetFour ![w, x, y, z]) 4 5
      ((w + y) * (x + z) ≡ 3 [ZMOD 8] ∨ (w + y) * (x + z) ≡ -3 [ZMOD 8]) := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp hw.symm
  obtain ⟨l, rfl⟩ := Int.modEq_iff_add_fac.mp hx.symm
  obtain ⟨m, rfl⟩ := Int.modEq_iff_add_fac.mp hy.symm
  obtain ⟨n, rfl⟩ := Int.modEq_iff_add_fac.mp hz.symm
  simp only [zero_add, add_comm (1 : ℤ)]
  let u := (2 * k + 2 * m + 1) * (2 * l + 2 * n + 1)
  have hu : (2 * k + (2 * m + 1)) * (2 * l + (2 * n + 1)) = u := by
    dsimp only [u]
    ring
  rw [hu]
  have h := (circulantDetFour_two_power_cases k l m n).2.2.2
  refine ⟨h.1, fun hn => h.2 ?_⟩
  have hodd : u ≡ 1 [ZMOD 2] := by
    have hk : 2 * k + 2 * m + 1 ≡ 1 [ZMOD 2] := by simp only [Int.ModEq]; omega
    have hl : 2 * l + 2 * n + 1 ≡ 1 [ZMOD 2] := by simp only [Int.ModEq]; omega
    simpa only [one_mul] using hk.mul hl
  change u ≡ 1 [ZMOD 8] ∨ u ≡ -1 [ZMOD 8]
  simp only [Int.ModEq] at hn hodd ⊢
  omega

private theorem adjacent_case {w x y z : ℤ}
    (h₀₂ : w + y ≡ 1 [ZMOD 2]) (h₁₃ : x + z ≡ 1 [ZMOD 2]) :
    TwoPowerCase (circulantDetFour ![w, x, y, z]) 4 5
      ((w + y) * (x + z) ≡ 3 [ZMOD 8] ∨ (w + y) * (x + z) ≡ -3 [ZMOD 8]) := by
  have rotate (a b c d : ℤ) (h : TwoPowerCase (circulantDetFour ![b, c, d, a]) 4 5
      ((b + d) * (c + a) ≡ 3 [ZMOD 8] ∨ (b + d) * (c + a) ≡ -3 [ZMOD 8])) :
      TwoPowerCase (circulantDetFour ![a, b, c, d]) 4 5
        ((a + c) * (b + d) ≡ 3 [ZMOD 8] ∨ (a + c) * (b + d) ≡ -3 [ZMOD 8]) := by
    rw [circulantDetFour_rotate, add_comm a c, mul_comm (c + a) (b + d)]
    exact h.neg
  by_cases hw : w ≡ 0 [ZMOD 2] <;> by_cases hx : x ≡ 0 [ZMOD 2]
  · exact even_even_odd_odd_case hw hx (by simp only [Int.ModEq] at *; omega)
      (by simp only [Int.ModEq] at *; omega)
  · apply rotate w x y z (rotate x y z w (rotate y z w x (even_even_odd_odd_case ?_ hw ?_ ?_)))
    all_goals simp only [Int.ModEq] at *; omega
  · apply rotate w x y z (even_even_odd_odd_case hx ?_ ?_ ?_)
    all_goals simp only [Int.ModEq] at *; omega
  · apply rotate w x y z (rotate x y z w (even_even_odd_odd_case ?_ ?_ ?_ ?_))
    all_goals simp only [Int.ModEq] at *; omega

private theorem c4SqB_modEq_c4SqC_two (a : Fin 4 × Fin 4 → ℤ) (i : Fin 4) :
    c4SqB a i ≡ c4SqC a i [ZMOD 2] := by
  simp only [c4SqB_apply, c4SqC_apply, Int.ModEq]
  omega

private theorem circulantDetFour_vec (v : Fin 4 → ℤ) :
    circulantDetFour ![v 0, v 1, v 2, v 3] = circulantDetFour v := by
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The power of $2$ in $D_4(b) D_4(c)$.** Let
$a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$ have sums $b_i$ and alternating sums
$c_i$, let $D_4$ be the $4 \times 4$ circulant determinant, put $D = D_4(b) D_4(c)$, and say
that $D \in 2^e \mathbb{Z}_{\mathrm{odd}}$ when $D = 2^e (2t + 1)$ for some integer $t$.
If every $b_i$ is even, then $D \in 2^8 \mathbb{Z}_{\mathrm{odd}}$ when
$b_0 + b_1 + b_2 + b_3 \equiv c_0 + c_1 + c_2 + c_3 \equiv 2 \pmod 4$, and $2^{12} \mid D$
otherwise. If every $b_i$ is odd, then $D \in 2^8 \mathbb{Z}_{\mathrm{odd}}$ under the same
condition, and $2^{11} \mid D$ otherwise. If $b_0 \equiv b_2$, $b_1 \equiv b_3$ and
$b_0 \not\equiv b_1 \pmod 2$, then $D \in 2^{10} \mathbb{Z}_{\mathrm{odd}}$ when
$b_0 - b_2 \equiv b_1 - b_3 \equiv c_0 - c_2 \equiv c_1 - c_3 \equiv 2 \pmod 4$, and
$2^{11} \mid D$ otherwise. If $b_0 + b_2$ and $b_1 + b_3$ are both odd, put
$u = (b_0 + b_2)(b_1 + b_3)$ and $v = (c_0 + c_2)(c_1 + c_3)$; then
$D \in 2^8 \mathbb{Z}_{\mathrm{odd}}$ when $u \equiv \pm 3$ and $v \equiv \pm 3 \pmod 8$, and
$2^9 \mid D$ otherwise.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 15 (`integers-2024-A30-lem-15`). -/
public theorem c4Sq_circulantDetFour_product_two_power (a : Fin 4 × Fin 4 → ℤ) :
    let b := c4SqB a
    let c := c4SqC a
    let D := circulantDetFour b * circulantDetFour c
    ((∀ i, b i ≡ 0 [ZMOD 2]) →
      (b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧ c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4] →
          ∃ t, D = 2 ^ 8 * (2 * t + 1)) ∧
        (¬ (b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧ c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4]) →
          2 ^ 12 ∣ D)) ∧
    ((∀ i, b i ≡ 1 [ZMOD 2]) →
      (b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧ c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4] →
          ∃ t, D = 2 ^ 8 * (2 * t + 1)) ∧
        (¬ (b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧ c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4]) →
          2 ^ 11 ∣ D)) ∧
    (b 0 ≡ b 2 [ZMOD 2] → b 1 ≡ b 3 [ZMOD 2] → ¬ b 0 ≡ b 1 [ZMOD 2] →
      (b 0 - b 2 ≡ 2 [ZMOD 4] ∧ b 1 - b 3 ≡ 2 [ZMOD 4] ∧ c 0 - c 2 ≡ 2 [ZMOD 4] ∧
          c 1 - c 3 ≡ 2 [ZMOD 4] → ∃ t, D = 2 ^ 10 * (2 * t + 1)) ∧
        (¬ (b 0 - b 2 ≡ 2 [ZMOD 4] ∧ b 1 - b 3 ≡ 2 [ZMOD 4] ∧ c 0 - c 2 ≡ 2 [ZMOD 4] ∧
          c 1 - c 3 ≡ 2 [ZMOD 4]) → 2 ^ 11 ∣ D)) ∧
    (b 0 + b 2 ≡ 1 [ZMOD 2] → b 1 + b 3 ≡ 1 [ZMOD 2] →
      let u := (b 0 + b 2) * (b 1 + b 3)
      let v := (c 0 + c 2) * (c 1 + c 3)
      ((u ≡ 3 [ZMOD 8] ∨ u ≡ -3 [ZMOD 8]) ∧ (v ≡ 3 [ZMOD 8] ∨ v ≡ -3 [ZMOD 8]) →
          ∃ t, D = 2 ^ 8 * (2 * t + 1)) ∧
        (¬ ((u ≡ 3 [ZMOD 8] ∨ u ≡ -3 [ZMOD 8]) ∧ (v ≡ 3 [ZMOD 8] ∨ v ≡ -3 [ZMOD 8])) →
          2 ^ 9 ∣ D)) := by
  intro b c D
  have hbc (i : Fin 4) : b i ≡ c i [ZMOD 2] := c4SqB_modEq_c4SqC_two a i
  have hD : D = circulantDetFour ![b 0, b 1, b 2, b 3] * circulantDetFour ![c 0, c 1, c 2, c 3] :=
    congrArg₂ (· * ·) (circulantDetFour_vec b).symm (circulantDetFour_vec c).symm
  rw [hD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb
    have hc (i : Fin 4) := (hbc i).symm.trans (hb i)
    have h := (all_even_case (hb 0) (hb 1) (hb 2) (hb 3)).mul
      (all_even_case (hc 0) (hc 1) (hc 2) (hc 3)) (r := 12) (by decide) (by decide)
      (by decide) (by decide)
    exact ⟨h.exact_pow, h.dvd_of_not⟩
  · intro hb
    have hc (i : Fin 4) := (hbc i).symm.trans (hb i)
    have h := (all_odd_case (hb 0) (hb 1) (hb 2) (hb 3)).1.mul
      (all_odd_case (hc 0) (hc 1) (hc 2) (hc 3)).1 (r := 11) (by decide) (by decide)
      (by decide) (by decide)
    exact ⟨h.exact_pow, h.dvd_of_not⟩
  · intro h₀₂ h₁₃ h₀₁
    have hc₀₂ := (hbc 0).symm.trans (h₀₂.trans (hbc 2))
    have hc₁₃ := (hbc 1).symm.trans (h₁₃.trans (hbc 3))
    have hc₀₁ : ¬ c 0 ≡ c 1 [ZMOD 2] := fun h => h₀₁ ((hbc 0).trans (h.trans (hbc 1).symm))
    have h := (alternating_case h₀₂ h₁₃ h₀₁).1.mul (alternating_case hc₀₂ hc₁₃ hc₀₁).1
      (r := 11) (by decide) (by decide) (by decide) (by decide)
    simpa only [and_assoc] using And.intro h.exact_pow h.dvd_of_not
  · intro h₀₂ h₁₃
    have hc₀₂ := ((hbc 0).add (hbc 2)).symm.trans h₀₂
    have hc₁₃ := ((hbc 1).add (hbc 3)).symm.trans h₁₃
    have h := (adjacent_case h₀₂ h₁₃).mul (adjacent_case hc₀₂ hc₁₃)
      (r := 9) (by decide) (by decide) (by decide) (by decide)
    exact ⟨h.exact_pow, h.dvd_of_not⟩

-- An exact power cannot be divisible by the next power of two.
private theorem not_dvd_succ_of_exact_pow {d : ℤ} {e : ℕ}
    (h : ∃ t : ℤ, d = 2 ^ e * (2 * t + 1)) : ¬ (2 : ℤ) ^ (e + 1) ∣ d := by
  rintro ⟨k, hk⟩
  obtain ⟨t, ht⟩ := h
  rw [pow_succ, mul_assoc, ht] at hk
  have hh := mul_left_cancel₀ (pow_ne_zero e (by decide : (2 : ℤ) ≠ 0)) hk
  omega

-- If the product valuation lies strictly between the two matched cases, exactly one is low.
private theorem TwoPowerCase.one_low_of_product {d f : ℤ} {m n e : ℕ} {p q : Prop}
    (hd : TwoPowerCase d m n p) (hf : TwoPowerCase f m n q) (hm : m + m < e)
    (hn : e < n + n) (h : ∃ t : ℤ, d * f = 2 ^ e * (2 * t + 1)) :
    (p ∧ ¬ q) ∨ (q ∧ ¬ p) := by
  have hmn : m ≤ n := by omega
  by_cases hp : p <;> by_cases hq : q
  · exfalso
    apply not_dvd_succ_of_exact_pow
      ((hd.mul hf hmn hmn (Nat.zero_le _) (Nat.zero_le _)).exact_pow ⟨hp, hq⟩)
    obtain ⟨t, ht⟩ := h
    exact (pow_dvd_pow 2 hm).trans ⟨2 * t + 1, ht⟩
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hq, hp⟩
  · exfalso
    apply not_dvd_succ_of_exact_pow h ((pow_dvd_pow 2 hn).trans ?_)
    rw [pow_add]
    exact mul_dvd_mul (hd.dvd_of_not hp) (hf.dvd_of_not hq)

private theorem odd_mul_mod_four {x y : ℤ} (hx : x ≡ 1 [ZMOD 2]) (hy : y ≡ 1 [ZMOD 2]) :
    x * y ≡ x + y - 1 [ZMOD 4] := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp hx.symm
  obtain ⟨l, rfl⟩ := Int.modEq_iff_add_fac.mp hy.symm
  exact Int.modEq_iff_dvd.mpr ⟨-(k * l), by ring⟩

private theorem even_mul_mod_four {x y : ℤ} (hx : x ≡ 0 [ZMOD 2]) (hy : y ≡ 0 [ZMOD 2]) :
    x * y ≡ 0 [ZMOD 4] :=
  Int.modEq_zero_iff_dvd.mpr
    (mul_dvd_mul (Int.modEq_zero_iff_dvd.mp hx) (Int.modEq_zero_iff_dvd.mp hy))

-- Opposite products of an alternating vector reduce to the sum of its odd entries minus one.
private theorem cross_mod_four_of_alternating {w x y z : ℤ}
    (hy : w ≡ y [ZMOD 2]) (hz : x ≡ z [ZMOD 2]) (h : ¬ w ≡ x [ZMOD 2]) :
    let s := w + x + y + z
    let q := w * y + x * z
    ((w - y ≡ 2 [ZMOD 4] ∧ x - z ≡ 2 [ZMOD 4]) → (s ≡ 2 [ZMOD 4] ∧ q ≡ -1 [ZMOD 4])) ∧
    ((w ≡ 0 [ZMOD 2] → w ≡ y [ZMOD 4]) ∧ (x ≡ 0 [ZMOD 2] → x ≡ z [ZMOD 4]) →
      (¬ s ≡ 2 [ZMOD 4]) → q ≡ -1 [ZMOD 4]) := by
  dsimp only
  have hres : w ≡ 0 [ZMOD 2] ∨ w ≡ 1 [ZMOD 2] := by simp only [Int.ModEq]; omega
  rcases hres with hw | hw
  · have hx : x ≡ 1 [ZMOD 2] := by simp only [Int.ModEq] at hw h ⊢; omega
    have hy' := hy.symm.trans hw
    have hz' := hz.symm.trans hx
    have hq := (even_mul_mod_four hw hy').add (odd_mul_mod_four hx hz')
    simp only [zero_add] at hq
    constructor
    · rintro ⟨he, ho⟩
      simp only [Int.ModEq] at *
      exact ⟨by omega, by omega⟩
    · intro he hs
      have he' := he.1 hw
      simp only [Int.ModEq] at *
      omega
  · have hx : x ≡ 0 [ZMOD 2] := by simp only [Int.ModEq] at hw h ⊢; omega
    have hy' := hy.symm.trans hw
    have hz' := hz.symm.trans hx
    have hq := (odd_mul_mod_four hw hy').add (even_mul_mod_four hx hz')
    simp only [add_zero] at hq
    constructor
    · rintro ⟨ho, he⟩
      simp only [Int.ModEq] at *
      exact ⟨by omega, by omega⟩
    · intro he hs
      have he' := he.2 hx
      simp only [Int.ModEq] at *
      omega

/-- **Two conditions forcing $b_0 b_2 + b_1 b_3 + c_0 c_2 + c_1 c_3 \equiv 2 \pmod 4$.** Let
$a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$ have sums $b_i$, alternating sums
$c_i$ and Gaussian integers $\beta$, $\gamma$; let $D_4$ be the $4 \times 4$ circulant
determinant, and put $D = D_4(b) D_4(c)$, $N = \beta \bar\beta \gamma \bar\gamma$ and
$Q = b_0 b_2 + b_1 b_3 + c_0 c_2 + c_1 c_3$. If every $b_i$ is odd and $D = 2^{11} (2t + 1)$
for some integer $t$, then $Q \equiv 2 \pmod 4$. If $b_0 \equiv b_2$, $b_1 \equiv b_3$ and
$b_0 \not\equiv b_1 \pmod 2$, and $D = 2^{11} (2t + 1)$ and $N = 2^4 (2s + 1)$ for some
integers $t$ and $s$, then $Q \equiv 2 \pmod 4$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 17 (`integers-2024-A30-lem-17`). -/
public theorem c4Sq_cross_sum_mod_four_of_two_power (a : Fin 4 × Fin 4 → ℤ) :
    let b := c4SqB a
    let c := c4SqC a
    let D := circulantDetFour b * circulantDetFour c
    let N := Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)
    let Q := b 0 * b 2 + b 1 * b 3 + c 0 * c 2 + c 1 * c 3
    ((∀ i, b i ≡ 1 [ZMOD 2]) → (∃ t, D = 2 ^ 11 * (2 * t + 1)) → Q ≡ 2 [ZMOD 4]) ∧
      (b 0 ≡ b 2 [ZMOD 2] → b 1 ≡ b 3 [ZMOD 2] → ¬ b 0 ≡ b 1 [ZMOD 2] →
        (∃ t, D = 2 ^ 11 * (2 * t + 1)) → (∃ t, N = 2 ^ 4 * (2 * t + 1)) → Q ≡ 2 [ZMOD 4]) := by
  intro b c D N Q
  have hbc (i : Fin 4) : b i ≡ c i [ZMOD 2] := c4SqB_modEq_c4SqC_two a i
  constructor
  · intro hb hD
    have hc (i : Fin 4) := (hbc i).symm.trans (hb i)
    obtain ⟨hbCase, hbHigh⟩ := all_odd_case (hb 0) (hb 1) (hb 2) (hb 3)
    obtain ⟨hcCase, hcHigh⟩ := all_odd_case (hc 0) (hc 1) (hc 2) (hc 3)
    rw [circulantDetFour_vec] at hbCase hbHigh hcCase hcHigh
    have cross {v : Fin 4 → ℤ} (hv : ∀ i, v i ≡ 1 [ZMOD 2]) :
        v 0 * v 2 + v 1 * v 3 ≡ v 0 + v 1 + v 2 + v 3 - 2 [ZMOD 4] := by
      convert (odd_mul_mod_four (hv 0) (hv 2)).add (odd_mul_mod_four (hv 1) (hv 3)) using 1
      ring
    have hq := (cross hb).add (cross hc)
    have pairs {v w : Fin 4 → ℤ} {p : Prop}
        (hv : TwoPowerCase (circulantDetFour v) 4 7 p)
        (hw : 2 ^ 9 ∣ circulantDetFour w)
        (hvw : ∃ t : ℤ, circulantDetFour v * circulantDetFour w = 2 ^ 11 * (2 * t + 1)) :
        False := by
      have hdvd := mul_dvd_mul (hv.dvd (by decide)) hw
      have hnext : (2 : ℤ) ^ (11 + 1) ∣ 2 ^ 4 * 2 ^ 9 := by decide
      exact not_dvd_succ_of_exact_pow hvw (hnext.trans hdvd)
    dsimp only [Q]
    rcases hbCase.one_low_of_product hcCase (by decide) (by decide) hD with h | h
    · have hp : c 0 + c 2 ≡ 0 [ZMOD 4] ∧ c 1 + c 3 ≡ 0 [ZMOD 4] := by
        by_contra hn
        exact pairs hbCase (hcHigh h.2 hn) hD
      obtain ⟨h₀, h₁⟩ := hp
      have hs := h.1
      simp only [Int.ModEq] at hq h₀ h₁ hs ⊢
      omega
    · have hp : b 0 + b 2 ≡ 0 [ZMOD 4] ∧ b 1 + b 3 ≡ 0 [ZMOD 4] := by
        by_contra hn
        apply pairs hcCase (hbHigh h.2 hn)
        simpa only [mul_comm (circulantDetFour c)] using hD
      obtain ⟨h₀, h₁⟩ := hp
      have hs := h.1
      simp only [Int.ModEq] at hq h₀ h₁ hs ⊢
      omega
  · intro h₀₂ h₁₃ h₀₁ hD hN
    have hc₀₂ := (hbc 0).symm.trans (h₀₂.trans (hbc 2))
    have hc₁₃ := (hbc 1).symm.trans (h₁₃.trans (hbc 3))
    have hc₀₁ : ¬ c 0 ≡ c 1 [ZMOD 2] := fun h => h₀₁ ((hbc 0).trans (h.trans (hbc 1).symm))
    have hsum : ¬ b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4] := by
      intro he
      have hb₀ : b 0 + b 2 ≡ 0 [ZMOD 2] := by simp only [Int.ModEq] at h₀₂ ⊢; omega
      have hb₁ : b 1 + b 3 ≡ 0 [ZMOD 2] := by simp only [Int.ModEq] at h₁₃ ⊢; omega
      have hN' : (2 : ℤ) ^ 8 ∣ N := ((c4Sq_norm_beta_gamma_two_power a).1 hb₀ hb₁).2 he
      exact not_dvd_succ_of_exact_pow hN ((by decide : (2 : ℤ) ^ (4 + 1) ∣ 2 ^ 8).trans hN')
    obtain ⟨hbCase, hbHigh⟩ := alternating_case h₀₂ h₁₃ h₀₁
    obtain ⟨hcCase, hcHigh⟩ := alternating_case hc₀₂ hc₁₃ hc₀₁
    rw [circulantDetFour_vec] at hbCase hbHigh hcCase hcHigh
    have hbCross := cross_mod_four_of_alternating h₀₂ h₁₃ h₀₁
    have hcCross := cross_mod_four_of_alternating hc₀₂ hc₁₃ hc₀₁
    have evenPair {v w : Fin 4 → ℤ} {p : Prop}
        (hv : TwoPowerCase (circulantDetFour v) 5 6 p)
        (hw : 2 ^ 7 ∣ circulantDetFour w)
        (hvw : ∃ t : ℤ, circulantDetFour v * circulantDetFour w = 2 ^ 11 * (2 * t + 1)) :
        False := by
      have hdvd := mul_dvd_mul (hv.dvd (by decide)) hw
      exact not_dvd_succ_of_exact_pow hvw hdvd
    have hq : (b 0 * b 2 + b 1 * b 3) + (c 0 * c 2 + c 1 * c 3) ≡ -1 + -1 [ZMOD 4] := by
      rcases hbCase.one_low_of_product hcCase (by decide) (by decide) hD with h | h
      · obtain ⟨hs, hq⟩ := hbCross.1 h.1
        refine hq.add (hcCross.2 ?_ (fun h' => hsum (hs.trans h'.symm)))
        by_contra hn
        exact evenPair hbCase (hcHigh h.2 hn) hD
      · obtain ⟨hs, hq⟩ := hcCross.1 h.1
        refine (hbCross.2 ?_ (fun h' => hsum (h'.trans hs.symm))).add hq
        by_contra hn
        apply evenPair hcCase (hbHigh h.2 hn)
        simpa only [mul_comm (circulantDetFour c)] using hD
    rw [show Q = (b 0 * b 2 + b 1 * b 3) + (c 0 * c 2 + c 1 * c 3) by dsimp only [Q]; ring]
    exact hq.trans (by decide)

end MetaMathlibExt
