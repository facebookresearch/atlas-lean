/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Asymmetric replay rates in a settlement game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AsymmetricReplayValue

/-- **Expected settlement for two independently mixed choices with mismatch replays.**
Each side chooses one of two rulings. Agreements pay the maximizing side two or one
according to the ruling. Of the two mismatches, one restarts with probability $a$
and the other with probability $b$; otherwise the payment is zero. A restart is
valued at $t$. The two mixes $x,y$ are the probabilities of the first ruling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns expected
payoffs from mixed choices. The continuation terms are specified here. -/
def pay (a b t x y : ℝ) := 2 * x * y + a * t * x * (1 - y) + b * t * (1 - x) * y + (1 - x) * (1 - y)

/-- **The same replay budget can conceal two different stationary settlement values.**
Both mismatch replay rates lie in $[0,1)$. A stationary value in $[0,1]$ is one
which each side can secure against every opposing mix when restarts use that same
value. It is uniquely $4/(3+\sqrt{9-8u})$, where $u=a+b-ab$. Two such pairs have
the same value exactly when their mismatch stopping probabilities have the same
product. At fixed sum of replay rates, dividing the budget evenly uniquely minimizes
the value: unequal treatment strictly favors the maximizing side even though its
total replay allowance is unchanged. This compares stationary security values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares mixed
returns. The restart-value formula and replay-budget comparison are derived here. -/
theorem replay (a b : ℝ) (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let U := fun a b : ℝ => a + b - a * b
    let V := fun u : ℝ => 4 / (3 + Real.sqrt (9 - 8 * u)); let v := V (U a b)
    let even := (a + b) / 2
    (∀ t : ℝ, (t ∈ I ∧ ∃ x ∈ I,∃ y ∈ I,
      (∀ z ∈ I, t≤pay a b t x z) ∧ ∀ z ∈ I, pay a b t z y≤t) ↔ t=v) ∧
      (∀ c ∈ Set.Ico (0 : ℝ) 1,∀ d ∈ Set.Ico (0 : ℝ) 1,
        V (U c d)=v ↔ (1 - c) * (1 - d)=(1 - a) * (1 - b)) ∧
      V (U even even)≤v ∧ (V (U even even)=v ↔ a=b) := by
  intro I U V v even
  have rangeU x y (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
      U x y ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [U]; exact ⟨by nlinarith only [hx.1, mul_nonneg hy.1 (sub_pos.mpr hx.2).le], by
      nlinarith only [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]⟩
  let u := U a b; have ur := rangeU a b ha hb
  have sq := Real.sq_sqrt (show 0≤9 - 8 * u by change 0≤9 - 8 * U a b; linarith only [ur.2])
  let D := Real.sqrt (9 - 8 * u); have dn : 0≤D := Real.sqrt_nonneg _
  have big : 1<D := by
    change D ^ 2=9 - 8 * u at sq; have h : u<1 := ur.2
    by_contra no; have le := not_lt.mp no
    nlinarith only [sq, h, mul_le_mul le le dn zero_le_one]
  have denom : 0<3 + D := by linarith
  have vr : v * (3 + D)=4 := div_mul_cancel₀ _ denom.ne'
  have vp : 0<v := div_pos (by norm_num) denom
  have vi : v ∈ I := ⟨vp.le, (div_le_one denom).2 (by linarith)⟩
  have fixed : u * v ^ 2 - 3 * v + 2=0 := by
    change D ^ 2=9 - 8 * u at sq; apply (mul_left_inj' (show (3 + D) ^ 2≠0 by positivity)).mp
    nlinarith only [congrArg (fun z : ℝ => z ^ 2 * u) vr,
      congrArg (fun z : ℝ => 3 * (3 + D) * z) vr, sq]
  have mono : StrictMonoOn V (Set.Ico (0 : ℝ) 1) := by
    intro x hx y hy lt; have root := Real.sqrt_lt_sqrt (show 0≤9 - 8 * y by linarith only [hy.2])
      (show 9 - 8 * y<9 - 8 * x by linarith only [lt])
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by linarith only [root])
  constructor
  · intro t; have saddle s (si : s ∈ I) :
        let d := 3 - (a + b) * s; let X := (1 - b * s) / d; let Y := (1 - a * s) / d
        let T := (2 - a * b * s ^ 2) / d
        0<d ∧ X ∈ I ∧ Y ∈ I ∧ (∀ z, pay a b s X z=T) ∧ ∀ z, pay a b s z Y=T := by
      intro d X Y T; have hA := mul_le_mul ha.2.le si.2 si.1 zero_le_one
      have hB := mul_le_mul hb.2.le si.2 si.1 zero_le_one
      have dr : 0<d := by dsimp [d]; nlinarith only [hA, hB]
      refine ⟨dr,⟨div_nonneg (by linarith) dr.le, (div_le_one dr).2 (by dsimp [d]; linarith)⟩,
        ⟨div_nonneg (by linarith) dr.le, (div_le_one dr).2 (by dsimp [d]; linarith)⟩, ?_, ?_⟩ <;>
        intro z <;> dsimp [pay, X, Y, T] <;> field_simp [dr.ne'] <;> dsimp [d] <;> ring
    constructor
    · rintro ⟨ht, x, hx, y, hy, low, high⟩; obtain ⟨pd, xi, yi, L, R⟩ := saddle t ht
      have lo := low _ yi; have hi := high _ xi; rw [R] at lo; rw [L] at hi
      have e := (div_eq_iff pd.ne').1 (le_antisymm hi lo)
      have eq : u * t ^ 2 - 3 * t + 2=0 := by dsimp [u, U]; nlinarith only [e]
      have zero : (t - v) * (3 - u * (t + v))=0 := by nlinarith only [eq, fixed]
      have sum := add_le_add ht.2 vi.2
      have bd := mul_le_mul ur.2.le sum (add_nonneg ht.1 vi.1) zero_le_one
      change u * (t + v)≤1 * (1 + 1) at bd
      have nz : 3 - u * (t + v)≠0 := by linarith only [bd]
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right nz)
    · rintro rfl; obtain ⟨pd, xi, yi, L, R⟩ := saddle v vi
      have e : (2 - a * b * v ^ 2) / (3 - (a + b) * v)=v := by
        apply (div_eq_iff pd.ne').2; dsimp [u, U] at fixed; nlinarith only [fixed]
      exact ⟨vi, _, xi, _, yi, fun z _ => ((L z).trans e).ge, fun z _ => ((R z).trans e).le⟩
  constructor
  · intro c hc d hd; change V (U c d)=V (U a b) ↔ _
    rw [mono.injOn.eq_iff (rangeU c d hc hd) ur]; dsimp [U]
    constructor <;> intro h <;> linarith only [h]
  · have er : even ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp [even]; linarith only [ha.1, hb.1], by dsimp [even]; linarith only [ha.2, hb.2]⟩
    have e := rangeU even even er er
    have ord : U even even≤U a b := by dsimp [U, even]; nlinarith only [sq_nonneg (a - b)]
    refine ⟨mono.monotoneOn e ur ord, ?_⟩; change V (U even even)=V (U a b) ↔ _
    rw [mono.injOn.eq_iff e ur]; dsimp [U, even]; constructor
    · intro h; nlinarith only [h, sq_nonneg (a - b)]
    · rintro rfl; ring

end MathlibExt.GameTheory.AsymmetricReplayValue
