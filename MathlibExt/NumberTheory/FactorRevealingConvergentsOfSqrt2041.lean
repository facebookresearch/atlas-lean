/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Factor-revealing convergents of the square root of 2041 -/

namespace MetaMathlibExt
open Finset GenContFract
private abbrev St :=
  ℤ × ℤ × ℤ

private def cycle : Fin 36 → St :=
  ![(45, 16, 5), (35, 51, 1), (16, 35, 1), (19, 48, 1), (29, 25, 2), (21, 64, 1), (43, 3, 29),
    (44, 35, 2), (26, 39, 1), (13, 48, 1), (35, 17, 4), (33, 56, 1), (23, 27, 2), (31, 40, 1),
    (9, 49, 1), (40, 9, 9), (41, 40, 2), (39, 13, 6), (39, 40, 2), (41, 9, 9), (40, 49, 1),
    (9, 40, 1), (31, 27, 2), (23, 56, 1), (33, 17, 4), (35, 48, 1), (13, 39, 1), (26, 35, 2),
    (44, 3, 29), (43, 64, 1), (21, 25, 2), (29, 48, 1), (19, 35, 1), (16, 51, 1), (35, 16, 5),
    (45, 1, 90)]

private def ix (n : ℕ) : Fin 36 :=
  ⟨n % 36, Nat.mod_lt _ (by decide)⟩

private theorem ixSucc (n : ℕ) : ix (n + 1) = ix n + 1 := by
  apply Fin.ext
  change _ = ((n % 36 + 1) % 36); simp [ix, Nat.mod_add_mod]

private def state : ℕ → St
  | 0 => (0, 1, 45)
  | n + 1 => cycle (ix n)

private abbrev m (n : ℕ) :=
  (state n).1

private abbrev d (n : ℕ) :=
  (state n).2.1

private abbrev digit (n : ℕ) :=
  (state n).2.2

private def fits (v w : St) : Prop :=
  0 < v.2.1 ∧
    v.2.2 * v.2.1 ≤ 45 + v.1 ∧
      46 + v.1 ≤ (v.2.2 + 1) * v.2.1 ∧
        w.1 = v.2.2 * v.2.1 - v.1 ∧ v.2.1 * w.2.1 = 2041 - w.1 ^ 2

private instance decFits (v w : St) : Decidable (fits v w) := by unfold fits; infer_instance

private theorem next (n : ℕ) : fits (state n) (state (n + 1)) := by
  cases n with
  | zero => decide +kernel
  | succ k =>
    change fits (cycle (ix k)) (cycle (ix (k + 1))); rw [ixSucc]
    exact (by decide +kernel : ∀ i : Fin 36, fits (cycle i) (cycle (i + 1))) _

private noncomputable abbrev D : ℝ :=
  Real.sqrt 2041

private noncomputable def v (n : ℕ) : ℝ :=
  (D + m n) / d n

private theorem sqD : D ^ 2 = 2041 :=
  Real.sq_sqrt (by norm_num)

private theorem frac (n : ℕ) :
    ⌊v n⌋ = digit n ∧ Int.fract (v n) ≠ 0 ∧ (Int.fract (v n))⁻¹ = v (n + 1) := by
  obtain ⟨pd, lo, up, hm, hd⟩ := next n
  have den : (0 : ℝ) < d n := by exact_mod_cast pd
  have den' : (0 : ℝ) < d (n + 1) := by exact_mod_cast (next (n + 1)).1
  have l : (digit n : ℝ) * d n ≤ 45 + m n := by exact_mod_cast lo
  have u : 46 + (m n : ℝ) ≤ (digit n + 1 : ℤ) * (d n : ℝ) := by exact_mod_cast up
  have left : (digit n : ℝ) < v n := by
    apply (lt_div_iff₀ den).mpr
    have := Real.sqrt_nonneg (2041 : ℝ); nlinarith [sqD]
  have right : v n < (digit n : ℝ) + 1 := by
    apply (div_lt_iff₀ den).mpr; push_cast at u
    nlinarith [sqD, Real.sqrt_nonneg (2041 : ℝ)]
  have fl := Int.floor_eq_iff.mpr ⟨left.le, right⟩
  refine ⟨fl, ?_, ?_⟩
  · rw [Int.fract, fl]; exact sub_ne_zero.mpr left.ne'
  rw [Int.fract, fl]
  have h1 : (m (n + 1) : ℝ) = (digit n : ℝ) * d n - m n := by exact_mod_cast hm
  have h2 : (d n : ℝ) * d (n + 1) = 2041 - (m (n + 1) : ℝ) ^ 2 := by exact_mod_cast hd
  apply inv_eq_of_mul_eq_one_right; unfold v; field_simp; rw [h1] at h2 ⊢; nlinarith [sqD]

private theorem stream (n : ℕ) :
    GenContFract.IntFractPair.stream D n = some (GenContFract.IntFractPair.of (v n)) := by
  induction n with
  | zero =>
    have h : v 0 = D := by change (D + ((0 : ℤ) : ℝ)) / ((1 : ℤ) : ℝ) = D; norm_num
    rw [h]; rfl
  | succ n ih =>
    rw [GenContFract.IntFractPair.stream_succ_of_some ih (frac n).2.1]
    change some (GenContFract.IntFractPair.of (Int.fract (v n))⁻¹) = _; rw [(frac n).2.2]

private theorem tail (n : ℕ) : (GenContFract.of D).s.get? n = some ⟨1, (digit (n + 1) : ℝ)⟩ := by
  have h := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream (n + 1))
  simpa only [IntFractPair.of, (frac (n + 1)).1] using h

private theorem headCF : (GenContFract.of D).h = 45 := by
  rw [GenContFract.of_h_eq_floor]; have e := (frac 0).1
  change ⌊(D + (0 : ℤ)) / (1 : ℤ)⌋ = 45 at e; norm_num at e; exact_mod_cast e

private abbrev Vec :=
  ℤ × ℤ

private def combine (a : ℤ) (x y : Vec) : Vec :=
  (a * x.1 + y.1, a * x.2 + y.2)

private def cont : ℕ → Vec × Vec
  | 0 => ((45, 1), (1, 0))
  | n + 1 =>
    let (x, y) := cont n;
    (combine (digit (n + 1)) x y, x)

private abbrev A (n : ℕ) :=
  (cont n).1.1

private abbrev B (n : ℕ) :=
  (cont n).1.2

private theorem conv (n : ℕ) : (GenContFract.of D).conts n = ⟨(A n : ℝ), (B n : ℝ)⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => rw [GenContFract.zeroth_cont_eq_h_one, headCF]; norm_num [A, B, cont]
  | one =>
    rw [GenContFract.first_cont_eq (tail 0), headCF]
    norm_num [cont, A, B, combine, state, cycle]
  | more n h0 h1 =>
    rw [GenContFract.conts_recurrence (tail (n + 1)) h0 h1]; congr 1
    · change _ = (((digit (n + 2) * A (n + 1) + A n) : ℤ) : ℝ); push_cast; ring
    · change _ = (((digit (n + 2) * B (n + 1) + B n) : ℤ) : ℝ); push_cast; ring

private abbrev U : ℤ :=
  15380575814145385

private abbrev V : ℤ :=
  340448239257108

private def act (x : Vec) : Vec :=
  (U * x.1 + 2041 * V * x.2, V * x.1 + U * x.2)

private theorem move (n : ℕ) : cont (n + 36) = (act (cont n).1, act (cont n).2) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change
      (combine (digit (n + 36 + 1)) (cont (n + 36)).1 (cont (n + 36)).2, (cont (n + 36)).1) =
        _
    have e : digit (n + 36 + 1) = digit (n + 1) := by
      change (cycle (ix (n + 36))).2.2 = (cycle (ix n)).2.2
      have z : ix (n + 36) = ix n := by apply Fin.ext; simp [ix]
      rw [z]
    rw [ih, e]; apply Prod.ext
    · apply Prod.ext <;> dsimp [cont, act, combine] <;> ring
    · rfl

private def Q (n : ℕ) :=
  A n ^ 2 - 2041 * B n ^ 2

private def gpair (n : ℕ) :=
  ((A n - (Q n).toNat.sqrt).gcd 2041, (A n + (Q n).toNat.sqrt).gcd 2041)

private theorem qper (n : ℕ) : Q (n + 36) = Q n := by
  unfold Q A B; rw [move]
  dsimp [act, U, V]; ring

private theorem twoBlocks (n : ℕ) : gpair (n + 72) = gpair n := by
  have e : A (n + 72) ≡ A n [ZMOD 2041] := by
    change A (n + 36 + 36) ≡ A n [ZMOD 2041]; unfold A; rw [move (n + 36), move n]
    apply Int.modEq_iff_dvd.mpr;
    refine
      ⟨-((U * U + 2041 * V * V - 1) / 2041) * (cont n).1.1 - 2 * U * V * (cont n).1.2, ?_⟩;
    dsimp [act, U, V]; ring
  have h : Q (n + 72) = Q n := (qper (n + 36)).trans (qper n)
  have gl {a b : ℤ} (eq : a ≡ b [ZMOD 2041]) : a.gcd 2041 = b.gcd 2041 := by
    rw [← Int.gcd_emod a, ← Int.gcd_emod b, eq]
  unfold gpair; rw [h]; exact Prod.ext (gl (e.sub_right _)) (gl (e.add_right _))

private def ind : Fin 5 → ℕ :=
  ![5, 15, 19, 29, 35]

private def gcds1 : Fin 5 → ℕ × ℕ :=
  ![(1, 2041), (1, 2041), (13, 157), (13, 157), (157, 13)]

private def gcds2 : Fin 5 → ℕ × ℕ :=
  ![(13, 157), (13, 157), (1, 2041), (1, 2041), (2041, 1)]

private theorem realMove (n : ℕ) :
    (A (n + 36) : ℝ) + (B (n + 36) : ℝ) * D = (U + V * D) * ((A n : ℝ) + (B n : ℝ) * D) := by
  change (((cont (n + 36)).1.1 : ℤ) : ℝ) + (((cont (n + 36)).1.2 : ℤ) : ℝ) * D = _
  rw [move]; dsimp only [act]; push_cast; linear_combination -((V : ℝ) * (B n : ℝ)) * sqD

private def digits : Fin 36 → ℤ :=
  ![5, 1, 1, 1, 2, 1, 29, 2, 1, 1, 4, 1, 2, 1, 1, 9, 2, 6, 2, 9, 1, 1, 2, 1, 4, 1, 1, 2, 29,
    1, 2, 1, 1, 1, 5, 90]

private theorem terms (n : ℕ) :
    (GenContFract.of D).s.get? n = some ⟨1, ((digits (ix n) : ℤ) : ℝ)⟩ := by
  rw [tail]; have e : ∀ j : Fin 36, (cycle j).2.2 = digits j := by decide +kernel
  rw [show digit (n + 1) = digits (ix n) from e _]

private theorem firstReturn (k : ℕ) (hp : 0 < k)
    (per : ∀ n, (GenContFract.of D).s.get? (n + k) = (GenContFract.of D).s.get? n) : 36 ≤ k := by
  by_contra! lt; have e := per 35; rw [terms, terms] at e
  have vals := congrArg (fun p : Option (GenContFract.Pair ℝ) ↦ p.map (fun t ↦ t.b)) e
  have d : digits (ix (35 + k)) = digits (ix 35) := by simpa using vals
  exact
    (by decide +kernel : ∀ i : Fin 36, 0 < i.val → digits (ix (35 + i.val)) ≠ digits (ix 35))
      ⟨k, lt⟩ hp d

/-- **Factor-revealing convergents of the square root of 2041**

For the convergents $A_i/B_i$ of $\sqrt{2041}$ start at $A_0/B_0=45/1$ and put
$Q_i=A_i^2-2041B_i^2$. The complete-quotient period has least length 36. Multiplying
$A_i+B_i\sqrt{2041}$ by $15380575814145385+340448239257108\sqrt{2041}$ advances one period.
This multiplier has norm one. Its integer coefficient is $-1$ modulo 13 and $1$ modulo 157.
In $0\le i<36$ the positive square norms are $64,9,9,64,1$ at $5,15,19,29,35$.
Writing $v=\sqrt{Q_i}$, the pairs $\gcd(A_i-v,2041),\gcd(A_i+v,2041)$ there are
$(1,2041),(1,2041),(13,157),(13,157),(157,13)$. In the next block they are
$(13,157),(13,157),(1,2041),(1,2041),(2041,1)$, and the pattern repeats after 72 steps.
The direct numerator gcd is 13 at indices 8, 17 and 26 in the first block and 1 elsewhere.

Source: Carl Pomerance, [A tale of two sieves](https://math.dartmouth.edu/~carlp/PDF/paper109.pdf#page=3),
pp. 1475–1476. The period and gcd computations use the continued-fraction alternative
for the modulus in the worked example. -/
public theorem factor_revealing_convergents_of_sqrt_2041 :
    let d : Fin 36 → ℤ :=
      ![5, 1, 1, 1, 2, 1, 29, 2, 1, 1, 4, 1, 2, 1, 1, 9, 2, 6, 2, 9, 1, 1, 2, 1, 4, 1, 1, 2,
        29, 1, 2, 1, 1, 1, 5, 90]
    let g := GenContFract.of (Real.sqrt 2041)
    let U : ℤ := 15380575814145385
    let V : ℤ := 340448239257108
    ∃ A B : ℕ → ℤ,
      let Q (i : ℕ) := (A i) ^ 2 - 2041 * (B i) ^ 2
      let G (i : ℕ) := ((A i - (Q i).toNat.sqrt).gcd 2041, (A i + (Q i).toNat.sqrt).gcd 2041)
      let f : Fin 5 → ℕ := ![5, 15, 19, 29, 35]
      g.h = 45 ∧
        (∀ i : ℕ, g.s.get? i = some ⟨1, (d ⟨i % 36, Nat.mod_lt _ (by decide)⟩ : ℝ)⟩) ∧
          (∀ k : ℕ, 0 < k → (∀ i, g.s.get? (i + k) = g.s.get? i) → 36 ≤ k) ∧
            (∀ i, g.conts i = ⟨(A i : ℝ), (B i : ℝ)⟩) ∧
              U ^ 2 - 2041 * V ^ 2 = 1 ∧
                U % 2041 = 1728 ∧
                  U % 13 = 12 ∧
                    U % 157 = 1 ∧
                      (∀ i,
                          (A (i + 36) : ℝ) + (B (i + 36) : ℝ) * Real.sqrt 2041 =
                            (U + V * Real.sqrt 2041) *
                              ((A i : ℝ) + (B i : ℝ) * Real.sqrt 2041)) ∧
                        (∀ i, Q (i + 36) = Q i) ∧
                          (∀ i : Fin 36,
                              (0 < Q i ∧ IsSquare (Q i)) ↔
                                (i.val ∈ ({ 5, 15, 19, 29, 35 } : Finset ℕ))) ∧
                            (∀ j : Fin 5,
                                Q (f j) = ![64, 9, 9, 64, 1] j ∧
                                  G (f j) =
                                      ![(1, 2041), (1, 2041), (13, 157), (13, 157), (157, 13)]
                                        j ∧
                                    G (f j + 36) =
                                      ![(13, 157), (13, 157), (1, 2041), (1, 2041), (2041, 1)]
                                        j) ∧
                              (∀ i : Fin 36,
                                  (A i).gcd 2041 =
                                    if i.val ∈ ({ 8, 17, 26 } : Finset ℕ) then 13 else 1) ∧
                                ∀ i, G (i + 72) = G i := by
  intro d g u v;
  refine
    ⟨A, B, headCF, terms, firstReturn, conv, by decide, by decide, by decide, by decide,
      realMove, qper, ?_, ?_, ?_, twoBlocks⟩
  · exact
      (by decide +kernel :
        ∀ i : Fin 36, (0 < Q i ∧ IsSquare (Q i)) ↔ i.val ∈ ({ 5, 15, 19, 29, 35 } : Finset ℕ))
  · exact
      (by decide +kernel :
        ∀ j : Fin 5,
          Q (ind j) = ![64, 9, 9, 64, 1] j ∧
            gpair (ind j) = gcds1 j ∧ gpair (ind j + 36) = gcds2 j)
  · exact
      (by decide +kernel :
        ∀ i : Fin 36, (A i).gcd 2041 = if i.val ∈ ({ 8, 17, 26 } : Finset ℕ) then 13 else 1)

end MetaMathlibExt
