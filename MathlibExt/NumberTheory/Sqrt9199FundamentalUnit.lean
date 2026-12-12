/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Pell
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

/-!
# The regular continued fraction for the square root of 9199

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08, worked real quadratic example.
-/

open scoped IntermediateField NumberField
namespace GenContFract
set_option maxRecDepth 6000

private noncomputable abbrev r :=
  Real.sqrt 9199

private def m (i : Fin 180) : ℤ :=
  (#[95, 79, 91, 71, 83, 67, 90, 92, 13, 73, 62, 57, 93, 94, 71, 55, 92, 88, 9, 85, 83,
          27, 50, 37, 53, 89, 91, 62, 43, 27, 94, 95, 79, 74, 72, 93, 87, 76, 92, 83, 49,
          54, 68, 82, 83, 57, 28, 71, 55, 92, 93, 17, 64, 62, 23, 79, 95, 91, 62, 78, 11,
          91, 89, 53, 82, 83, 85, 56, 73, 77, 32, 43, 55, 71, 61, 22, 83, 93, 82, 17, 73,
          56, 85, 83, 82, 83, 71, 91, 79, 95, 95, 79, 91, 71, 83, 82, 83, 85, 56, 73, 17,
          82, 93, 83, 22, 61, 71, 55, 43, 32, 77, 73, 56, 85, 83, 82, 53, 89, 91, 11, 78,
          62, 91, 95, 79, 23, 62, 64, 17, 93, 92, 55, 71, 28, 57, 83, 82, 68, 54, 49, 83,
          92, 76, 87, 93, 72, 74, 79, 95, 94, 27, 43, 62, 91, 89, 53, 37, 50, 27, 83, 85,
          9, 88, 92, 55, 71, 94, 93, 57, 62, 73, 13, 92, 90, 67, 83, 71, 91, 79, 95] :
        Array ℤ).getD
    i.val 0

private def d (i : Fin 180) : ℤ :=
  (#[174, 17, 54, 77, 30, 157, 7, 105, 86, 45, 119, 50, 11, 33, 126, 49, 15, 97, 94, 21,
          110, 77, 87, 90, 71, 18, 51, 105, 70, 121, 3, 58, 51, 73, 55, 10, 163, 21, 35,
          66, 103, 61, 75, 33, 70, 85, 99, 42, 147, 5, 110, 81, 63, 85, 102, 29, 6, 153,
          35, 89, 102, 9, 142, 45, 55, 42, 47, 129, 30, 109, 75, 98, 63, 66, 83, 105, 22,
          25, 99, 90, 43, 141, 14, 165, 15, 154, 27, 34, 87, 2, 87, 34, 27, 154, 15, 165,
          14, 141, 43, 90, 99, 25, 22, 105, 83, 66, 63, 98, 75, 109, 30, 129, 47, 42, 55,
          45, 142, 9, 102, 89, 35, 153, 6, 29, 102, 85, 63, 81, 110, 5, 147, 42, 99, 85,
          70, 33, 75, 61, 103, 66, 35, 21, 163, 10, 55, 73, 51, 58, 3, 121, 70, 105, 51,
          18, 71, 90, 87, 77, 110, 21, 94, 97, 15, 49, 126, 33, 11, 50, 119, 45, 86, 105,
          7, 157, 30, 77, 54, 17, 174, 1] :
        Array ℤ).getD
    i.val 0

private def digit (i : Fin 180) : ℤ :=
  (#[1, 10, 3, 2, 5, 1, 26, 1, 1, 3, 1, 3, 17, 5, 1, 3, 12, 1, 1, 8, 1, 1, 1, 1, 2, 10, 3,
          1, 1, 1, 63, 3, 3, 2, 3, 18, 1, 8, 5, 2, 1, 2, 2, 5, 2, 1, 1, 3, 1, 37, 1, 1, 2,
          1, 1, 6, 31, 1, 4, 1, 1, 20, 1, 3, 3, 4, 3, 1, 5, 1, 1, 1, 2, 2, 1, 1, 8, 7, 1,
          1, 3, 1, 12, 1, 11, 1, 6, 5, 2, 95, 2, 5, 6, 1, 11, 1, 12, 1, 3, 1, 1, 7, 8, 1,
          1, 2, 2, 1, 1, 1, 5, 1, 3, 4, 3, 3, 1, 20, 1, 1, 4, 1, 31, 6, 1, 1, 2, 1, 1, 37,
          1, 3, 1, 1, 2, 5, 2, 2, 1, 2, 5, 8, 1, 18, 3, 2, 3, 3, 63, 1, 1, 1, 3, 10, 2, 1,
          1, 1, 1, 8, 1, 1, 12, 3, 1, 5, 17, 3, 1, 3, 1, 1, 26, 1, 5, 2, 3, 10, 1, 190] :
        Array ℤ).getD
    i.val 0

private def advance (a : ℤ) (p q : ℤ × ℤ) : ℤ × ℤ :=
  (a * q.1 + p.1, a * q.2 + p.2)

private def consecutive : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (95, 1))
  | n + 1 =>
    let p := consecutive n
    (p.2, advance (digit (Fin.ofNat 180 n)) p.1 p.2)

private noncomputable def u (j : Fin 180) : ℝ :=
  (r + m j) / d j

private lemma sq9199 : r ^ 2 = 9199 :=
  Real.sq_sqrt (by norm_num)

private lemma bounds9199 : 95 < r ∧ r < 96 := by
  constructor <;> nlinarith [sq9199, Real.sqrt_nonneg 9199]

private lemma data9199 :
    ∀ j : Fin 180,
      0 < d j ∧
        digit j * d j ≤ 95 + m j ∧
          96 + m j ≤ (digit j + 1) * d j ∧
            m (j + 1) = digit j * d j - m j ∧ d j * d (j + 1) = 9199 - m (j + 1) ^ 2 :=
  by decide +kernel

private lemma floor9199 (j : Fin 180) : ⌊u j⌋ = digit j := by
  obtain ⟨hd, hl, hu, -⟩ := data9199 j
  rw [Int.floor_eq_iff]; dsimp [u]
  have H : (0 : ℝ) < d j := by exact_mod_cast hd
  rw [le_div_iff₀ H, div_lt_iff₀ H]; constructor
  · have : (digit j : ℝ) * d j ≤ 95 + m j := by exact_mod_cast hl
    linarith [bounds9199.1]
  · have : (96 : ℝ) + m j ≤ (digit j + 1 : ℤ) * d j := by exact_mod_cast hu
    push_cast at this; linarith [bounds9199.2]

private lemma step9199 (j : Fin 180) : Int.fract (u j) * u (j + 1) = 1 := by
  obtain ⟨hd, _, _, hm, he⟩ := data9199 j
  have hd' := (data9199 (j + 1)).1
  have H : (m (j + 1) : ℝ) = digit j * d j - m j := by exact_mod_cast hm
  have E : (d j : ℝ) * d (j + 1) = 9199 - (m (j + 1) : ℝ) ^ 2 := by exact_mod_cast he
  rw [Int.fract, floor9199]; dsimp [u]; field_simp
  linear_combination sq9199 - E + (r + m (j + 1)) * H

private abbrev num : ℕ :=
  1053344927816119107196375157694929519417266955491964582169476720418214485349747839063034640

private abbrev den : ℕ :=
  10982476911143937022341031003918681914153735132652023268221576527593244593149235240351449

private lemma period :
    let g := GenContFract.of (Real.sqrt 9199)
    (∀ k : ℕ, (∀ n, g.s.get? (n + k) = g.s.get? n) ↔ 180 ∣ k) ∧
      g.convs 179 =
        (num : ℝ) /
          den := by
  intro g
  have fl : ⌊r⌋ = 95 :=
    Int.floor_eq_iff.mpr (by norm_num; exact ⟨bounds9199.1.le, bounds9199.2⟩)
  have gh : g.h = 95 := by change ((⌊r⌋ : ℤ) : ℝ) = 95; rw [fl]; rfl
  have first : Int.fract r * u 0 = 1 := by
    rw [Int.fract, fl]
    change (r - 95) * ((r + 95) / 174) = 1; nlinarith [sq9199]
  have stream (n : ℕ) :
    IntFractPair.stream r (n + 1) = some (IntFractPair.of (u (Fin.ofNat 180 n))) := by
    induction n with
    |
      zero =>
      have nz : Int.fract r ≠ 0 := fun e => by
        rw [e, zero_mul] at first
        norm_num at first
      rw [IntFractPair.stream_succ_of_some (IntFractPair.stream_zero r) nz]
      congr 2; exact inv_eq_of_mul_eq_one_right first
    | succ n ih =>
      let j := (Fin.ofNat 180 n)
      have hs := step9199 j
      have nz : Int.fract (u j) ≠ 0 := fun e => by rw [e, zero_mul] at hs; norm_num at hs
      have eqj : Fin.ofNat 180 (n + 1) = j + 1 :=
        Fin.ext (by change (n + 1) % 180 = (n % 180 + 1) % 180; omega)
      rw [IntFractPair.stream_succ_of_some ih nz, eqj]
      congr 2; exact inv_eq_of_mul_eq_one_right hs
  have tail (n : ℕ) : g.s.get? n = some ⟨1, (digit (Fin.ofNat 180 n) : ℝ)⟩ := by
    have H := get?_of_eq_some_of_succ_get?_intFractPair_stream (stream n)
    simpa only [IntFractPair.of, floor9199] using H
  constructor
  · intro k; constructor
    · intro h
      have he := h 179; rw [tail, tail] at he
      have hdig : digit (Fin.ofNat 180 (179 + k)) = 190 := by
        have he' := congrArg (Option.map Pair.b) he
        have hx :
          (digit (Fin.ofNat 180 (179 + k)) : ℝ) = (digit (Fin.ofNat 180 179) : ℝ) :=
          Option.some.inj he'
        exact_mod_cast hx
      have unique : ∀ j : Fin 180, digit j = 190 → j = 179 := by decide +kernel
      have hj := congrArg Fin.val (unique _ hdig)
      change (179 + k) % 180 = 179 at hj; omega
    · rintro ⟨e, rfl⟩ n; rw [tail, tail]
      rw [show Fin.ofNat 180 (n + 180 * e) = Fin.ofNat 180 n by
          apply Fin.ext
          change (n + 180 * e) % 180 = n % 180; omega]
  · change (g.contsAux 180).a / (g.contsAux 180).b = _
    have cert (n : ℕ) :
      g.contsAux n = ⟨((consecutive n).1.1 : ℝ), ((consecutive n).1.2 : ℝ)⟩ ∧
        g.contsAux (n + 1) = ⟨((consecutive n).2.1 : ℝ), ((consecutive n).2.2 : ℝ)⟩ := by
      induction n with
      | zero => simp [consecutive, contsAux, gh]
      | succ n ih =>
        exact
          ⟨ih.2, by
            simp [contsAux, tail, ih.1, ih.2, consecutive, advance, nextConts, nextNum,
              nextDen]⟩
    have calcVal :
      (consecutive 179).2 =
        ((num : ℤ),
          (den : ℤ)) :=
      by decide +kernel
    rw [(cert 179).2, calcVal]; norm_num

private def bracket (i : Fin 44) : ℕ :=
  (#[725722029366657405451137219010410617191393702, 640968773666806946412549949479,
          19048911115424122917127, 580350182216956832, 566113404569617, 4002593808077,
          97593317177, 5431573077, 538679024, 81321695, 16824289, 4435466, 1414672,
          525464, 220899, 102830, 52113, 28368, 16411, 10002, 6376, 4227, 2900, 2050,
          1489, 1107, 841, 650, 512, 409, 332, 272, 226, 190, 161, 138, 119, 103, 90, 79,
          70, 63, 56, 50] :
        Array ℕ).getD
    i.val 0

private def cheb (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
    let q := cheb a n
    (a * q.1 + (a * a - 1) * q.2, q.1 + a * q.2)

private lemma mono {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    (cheb a n).1 ≤ (cheb b n).1 ∧ (cheb a n).2 ≤ (cheb b n).2 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    simp only [cheb]
    constructor <;> gcongr <;>
      first
      | exact ih.1
      | exact ih.2

private lemma growth (a n : ℕ) : a ^ n ≤ (cheb a n).1 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    simp only [cheb, pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.le_add_right ..)

open Pell Pell.Solution₁

private lemma coord (u : Solution₁ 9199) (a : ℕ) (ha : u.x = a) (_hn : 0 < a) (n : ℕ) :
    (u ^ n).x = (cheb a n).1 ∧ (u ^ n).y = u.y * (cheb a n).2 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    have h := u.prop_x
    rw [ha] at h
    simp only [pow_succ, x_mul, y_mul, cheb, ih.1, ih.2, ha, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by nlinarith : 1 ≤ a * a), Nat.cast_one]
    constructor
    · linear_combination -((cheb a n).2 : ℤ) * h
    · ring

private def fundamental : Solution₁ 9199 :=
  .mk num den (by decide +kernel)

private lemma least : IsFundamental fundamental := by
  obtain ⟨u, hu⟩ :=
    IsFundamental.exists_of_not_isSquare (d := 9199) (by decide) (by norm_num)
  obtain ⟨n, h⟩ :=
    hu.eq_pow_of_nonneg (a := fundamental) (by decide +kernel) (by decide +kernel)
  let a := u.x.toNat
  have ac : u.x = (a : ℤ) := (Int.toNat_of_nonneg hu.x_pos.le).symm
  have lo : 96 ≤ a := by
    have prop := u.prop; have hy := hu.2.1; have hx := hu.1; rw [ac] at prop hx
    by_contra! h; have h' : (a : ℤ) ≤ 95 := by exact_mod_cast (by omega : a ≤ 95)
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (a : ℤ)) h', sq_nonneg (u.y - 1)]
  have val : num = (cheb a n).1 := by
    have e := congrArg Solution₁.x h; rw [(coord _ _ ac (by omega) n).1] at e
    change (num : ℤ) = ↑(cheb a n).1 at e
    exact_mod_cast e
  have bound : n < 46 := by
    by_contra! no; have h1 := Nat.pow_le_pow_right (by decide : 0 < 96) no
    have h2 := Nat.pow_le_pow_left lo n; have h3 := growth a n
    have big : num < 96 ^ 46 := by decide +kernel
    omega
  have ab :
    ∀ j : Fin 44,
      (cheb (bracket j) (j.val + 2)).1 < num ∧
        num < (cheb (bracket j + 1) (j.val + 2)).1 :=
    by decide +kernel
  have n1 : n = 1 := by
    rcases n with _ | n
    · simp only [cheb] at val; exact False.elim ((by decide +kernel : num ≠ 1) val)
    rcases n with _ | n
    · rfl
    let j : Fin 44 := ⟨n, by omega⟩
    have lim := ab j
    change
      (cheb (bracket j) (n + 2)).1 < num ∧ num < (cheb (bracket j + 1) (n + 2)).1 at lim
    change num = (cheb a (n + 2)).1 at val
    rcases le_or_gt a (bracket j) with le | lt
    · exact False.elim (by have := (mono le (n + 2)).1; omega)
    · exact
        False.elim (by have := (mono (show bracket j + 1 ≤ a by omega) (n + 2)).1; omega)
  rw [n1, pow_one] at h; rwa [h]

private lemma allNorm (u : (ℤ√9199)ˣ) : (u.val).norm = 1 := by
  have h := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  rcases Int.natAbs_eq_natAbs_iff.mp (show u.val.norm.natAbs = (1 : ℤ).natAbs from h) with
    e | e
  · exact e
  · have bad : ∀ a b : ZMod 4, a ^ 2 - 9199 * b ^ 2 ≠ -1 := by decide +kernel
    apply False.elim; apply bad u.val.re u.val.im
    change u.val.re * u.val.re - 9199 * u.val.im * u.val.im = -1 at e
    simpa [pow_two, mul_assoc] using congrArg (Int.castRingHom (ZMod 4)) e

private lemma allUnits (v : (ℤ√9199)ˣ) :
    ∃ n : ℤ,
      v = (Unitary.toUnits fundamental) ^ n ∨ v = -(Unitary.toUnits fundamental) ^ n := by
  let s : Solution₁ 9199 := ⟨v.val, Zsqrtd.norm_eq_one_iff_mem_unitary.mp (allNorm v)⟩
  let F : Solution₁ 9199 →* (ℤ√9199)ˣ := Unitary.toUnits
  have idv : F s = v := Units.ext rfl
  change ∃ n : ℤ, v = F fundamental ^ n ∨ v = -(F fundamental ^ n)
  obtain ⟨n, h | h⟩ := least.eq_zpow_or_neg_zpow s
  · exact ⟨n, Or.inl (idv.symm.trans ((congrArg F h).trans (map_zpow ..)))⟩
  · refine ⟨n, Or.inr ?_⟩; rw [← map_zpow F]; apply Units.ext
    exact congrArg (fun t : Solution₁ 9199 => t.val) h

open Polynomial

private lemma quadraticDim : Module.finrank ℚ ℚ⟮Real.sqrt 9199⟯ = 2 := by
  let f := (Polynomial.X ^ 2 - Polynomial.C 9199 : ℚ[X])
  have irr : Irreducible f :=
    (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr
      (by
        intro b h
        exact (by norm_num : ¬IsSquare (9199 : ℚ)) ⟨b, by simpa [pow_two] using h.symm⟩)
  have mon : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have root : Polynomial.aeval (Real.sqrt 9199) f = 0 := by
    simp [f, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 9199)]
  rw [IntermediateField.adjoin.finrank ⟨f, mon, root⟩, ←
    minpoly.eq_of_irreducible_of_monic irr root mon]
  exact Polynomial.natDegree_X_pow_sub_C _

/--
**The square root of 9199 has period 180, and its 179th convergent gives the fundamental unit.**
Counting the integer part as convergent zero, the numerator and denominator are the
coefficients of the least unit greater than one. Every unit is a signed integer power of it.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Chapter 5, real quadratic example on p. 91. The exact period, coefficients and certificates of minimality are calculated here.
-/
public theorem sqrt_9199_period_and_fundamental_unit :
    let K := ℚ⟮Real.sqrt 9199⟯
    let g := GenContFract.of (Real.sqrt 9199)
    let P : ℕ :=
      1053344927816119107196375157694929519417266955491964582169476720418214485349747839063034640
    let Q : ℕ :=
      10982476911143937022341031003918681914153735132652023268221576527593244593149235240351449
    (∀ k : ℕ, (∀ n, g.s.get? (n + k) = g.s.get? n) ↔ 180 ∣ k) ∧
      g.convs 179 = P / Q ∧
        (P : ℤ) ^ 2 - 9199 * (Q : ℤ) ^ 2 = 1 ∧
          ∃ u : (𝓞 K)ˣ,
            ((u.val : K) : ℝ) = P + Q * Real.sqrt 9199 ∧
              1 < ((u.val : K) : ℝ) ∧
                (∀ v : (𝓞 K)ˣ,
                    1 < ((v.val : K) : ℝ) → ((u.val : K) : ℝ) ≤ ((v.val : K) : ℝ)) ∧
                  ∀ v : (𝓞 K)ˣ, ∃ n : ℤ, v = u ^ n ∨ v = -(u ^ n) := by
  intro K g P Q
  refine ⟨period.1, period.2, by decide +kernel, ?_⟩
  let θ : K := IntermediateField.AdjoinSimple.gen ℚ (Real.sqrt 9199)
  have sq : θ ^ 2 = (9199 : ℤ) := Subtype.ext sq9199
  let fd : FiniteDimensional ℚ K :=
    FiniteDimensional.of_finrank_pos
      (by rw [show Module.finrank ℚ K = 2 from quadraticDim]; decide)
  let nf : NumberField K := NumberField.of_module_finite ℚ K
  let z : 𝓞 K := ⟨θ, IsIntegral.of_pow (n := 2) (by decide) (sq ▸ isIntegral_intCast _)⟩
  let r0 : { s : 𝓞 K // s * s = (9199 : ℤ) } :=
    ⟨z, Subtype.ext (show θ * θ = (9199 : ℤ) by simpa [pow_two] using sq)⟩
  let f := Zsqrtd.lift r0
  have bij : Function.Bijective f := by
    refine
      ⟨Zsqrtd.lift_injective r0 (fun n e => (by norm_num : ¬IsSquare (9199 : ℤ)) ⟨n, e⟩),
        ?_⟩
    intro b
    obtain ⟨a, c, e⟩ :=
      (NumberField.mem_integralClosure_iff_of_sq_eq quadraticDim sq
            (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide) b.val).mp
        b.property
    refine ⟨⟨a, c⟩, Subtype.ext ?_⟩; change (a : K) + c * θ = b.val; simpa using e.symm
  let E := Units.mapEquiv (RingEquiv.ofBijective f bij).toMulEquiv
  let u := E (Unitary.toUnits fundamental)
  let ι := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  let val := (Units.coeHom ℝ).comp (Units.map ι.toMonoidHom)
  have defv (v : (𝓞 K)ˣ) : val v = ((v.val : K) : ℝ) := rfl
  have uval : val u = P + Q * Real.sqrt 9199 := by
    change (num : ℝ) + den * Real.sqrt 9199 = _; rfl
  have gt : 1 < val u := by
    rw [uval]
    exact
      lt_of_lt_of_le (show (1 : ℝ) < P by norm_num [P])
        (le_add_of_nonneg_right (by positivity))
  have powers (v : (𝓞 K)ˣ) : ∃ n : ℤ, v = u ^ n ∨ v = -(u ^ n) := by
    obtain ⟨w, rfl⟩ := E.surjective v; obtain ⟨n, h | h⟩ := allUnits w
    · exact ⟨n, Or.inl ((congrArg E h).trans (map_zpow ..))⟩
    · refine ⟨n, Or.inr ?_⟩; rw [h, ← map_zpow E]; apply Units.ext; exact map_neg f _
  refine ⟨u, uval, gt, ?_, powers⟩; intro v hv; obtain ⟨n, h | h⟩ := powers v
  · change val u ≤ val v; rw [h, map_zpow]; change 1 < val v at hv; rw [h, map_zpow] at hv
    have ne : (1 : ℤ) ≤ n := by
      by_contra! no
      exact (not_lt_of_ge (zpow_le_one_of_nonpos₀ gt.le (by omega))) hv
    simpa using zpow_le_zpow_right₀ gt.le ne
  · have eq : val v = -(val u) ^ n := by
      rw [h, ← map_zpow val]
      change ι (-((u ^ n).val)) = -ι ((u ^ n).val); exact map_neg ..
    change 1 < val v at hv; rw [eq] at hv; have := zpow_pos (zero_lt_one.trans gt) n
    linarith


end GenContFract
