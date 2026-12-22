/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Heights on the thrice-punctured line
-/
namespace AnharmonicLineHeights
open Filter Real
open scoped Topology goldenRatio
private abbrev V :=
  Fin 3 → ℕ

private def coords (u v w : ℕ) : V :=
  ![u * v * w, v * w ^ 2, u ^ 3]

private def height (z : V) : ℕ :=
  max (z 0) (max (z 1) (z 2))

private def primitive (z : V) : Prop :=
  Nat.gcd (Nat.gcd (z 0) (z 1)) (z 2) = 1

private lemma prim (u v w : ℕ) (h : u.Coprime v) (j : u.Coprime w) :
    primitive (coords u v w) := by
  change Nat.gcd (Nat.gcd (u * v * w) (v * w ^ 2)) (u ^ 3) = 1
  rw [show u * v * w = u * (v * w) by ring, show v * w ^ 2 = w * (v * w) by ring,
    Nat.gcd_mul_right, j.gcd_eq_one, one_mul]
  exact ((h.mul_right j).symm.pow_right 3).gcd_eq_one

private def forms (a b : ℕ) : Fin 6 → V :=
  let c := a + b
  ![coords a b c, coords a c b, coords c b a, coords c a b, coords b c a, coords b a c]

private def orbit (r : ℚ) : Fin 6 → ℚ :=
  ![r, 1 - r, 1 / r, 1 - 1 / r, 1 / (1 - r), r / (r - 1)]

private lemma absP {x y : ℚ} (h : 0 ≤ y) (e : x = y) : |x| = y := by
  rw [e, abs_of_nonneg h]

private lemma absN {x y : ℚ} (h : 0 ≤ y) (e : x = -y) : |x| = y := by
  rw [e, abs_neg, abs_of_nonneg h]

private lemma orbitCoord (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (j : Fin 6) :
    let r := orbit ((a + b : ℕ) / (a : ℚ)) j
    let z := forms a b j
    0 < z 0 ∧ |r| = (z 1 : ℚ) / z 0 ∧ |1 / (r * (r - 1))| = (z 2 : ℚ) / z 0 := by
  intro r z; have h1 : (0 : ℚ) < a := by exact_mod_cast ha
  have h2 : (0 : ℚ) < b := by exact_mod_cast hb
  have hc : 0 < (a : ℚ) + b := by positivity
  let A : ℚ := a; let B : ℚ := b; let C : ℚ := A + B
  have nzA : A ≠ 0 := h1.ne'; have nzB : B ≠ 0 := h2.ne'; have nzC : C ≠ 0 := hc.ne'
  have nzSum : A + B ≠ 0 := nzC
  have ca : C / A - 1 = B / A := by unfold C; field_simp; ring
  have ac : 1 - C / A = -B / A := by unfold C; field_simp; ring
  have ia : 1 / (C / A) = A / C := by field_simp
  have ib : 1 - 1 / (C / A) = B / C := by rw [ia]; unfold C; field_simp; ring
  have ic : 1 / (1 - C / A) = -A / B := by rw [ac]; field_simp
  have cd : (C / A) / (C / A - 1) = C / B := by rw [ca]; field_simp
  have chart (x u v w : ℚ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (e : |x| = w / u)
    (d : |x - 1| = v / u) :
    |x| = v * w ^ 2 / (u * v * w) ∧ |1 / (x * (x - 1))| = u ^ 3 / (u * v * w) := by
    rw [abs_div, abs_one, abs_mul, e, d]; constructor <;> field_simp
  fin_cases j
  · dsimp [z, r, forms, coords, orbit]; push_cast; refine ⟨by positivity, ?_⟩
    change |C / A| = _ ∧ _; apply chart (C / A) A B C h1 h2 hc
    · exact abs_of_pos (div_pos hc h1)
    · apply absP (by positivity); exact ca
  · dsimp [z, r, forms, coords, orbit]; push_cast; refine ⟨by positivity, ?_⟩
    change |1 - C / A| = _ ∧ _; apply chart (1 - C / A) A C B h1 hc h2
    · rw [ac]; rw [neg_div, abs_neg]; exact abs_of_pos (div_pos h2 h1)
    · rw [ac]; apply absN (by positivity); unfold C; field_simp; ring
  · dsimp [z, r, forms, coords, orbit]; push_cast; refine ⟨by positivity, ?_⟩
    change |1 / (C / A)| = _ ∧ _; apply chart (1 / (C / A)) C B A hc h2 h1
    · rw [ia]; exact abs_of_pos (div_pos h1 hc)
    · rw [ia]; apply absN (by positivity); unfold C; field_simp; ring
  · dsimp [z, r, forms, coords, orbit]; push_cast; refine ⟨by positivity, ?_⟩
    change |1 - 1 / (C / A)| = _ ∧ _; apply chart (1 - 1 / (C / A)) C A B hc h1 h2
    · rw [ib]; exact abs_of_pos (div_pos h2 hc)
    · rw [ib]; apply absN (by positivity); unfold C; field_simp; ring
  · dsimp [z, r, forms, coords, orbit]; push_cast; refine ⟨by positivity, ?_⟩
    change |1 / (1 - C / A)| = _ ∧ _; apply chart (1 / (1 - C / A)) B C A h2 hc h1
    · rw [ic]; rw [neg_div, abs_neg]; exact abs_of_pos (div_pos h1 h2)
    · rw [ic]; apply absN (by positivity); unfold C; field_simp; ring
  · dsimp [z, r, forms, coords, orbit]; push_cast; refine ⟨by positivity, ?_⟩
    change |(C / A) / (C / A - 1)| = _ ∧ _
    apply chart ((C / A) / (C / A - 1)) B A C h2 h1 hc
    · rw [cd]; exact abs_of_pos (div_pos hc h2)
    · rw [cd]; apply absP (by positivity); unfold C; field_simp; ring

private lemma minVal (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    IsLeast (Set.range (fun j => height (forms a b j))) (max (a * b * (a + b)) (b ^ 3)) := by
  have ac : a ≤ a + b := by omega
  have bc : b ≤ a + b := by omega
  have A : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hab 3
  have C : b ^ 3 ≤ (a + b) ^ 3 := Nat.pow_le_pow_left bc 3
  have ba : b ^ 3 ≤ (a + b) * b ^ 2 := by
    calc
      b ^ 3 = b * b ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ bc
  have ca : b ^ 3 ≤ b * (a + b) ^ 2 := by
    calc
      b ^ 3 = b * b ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bc 2)
  have aa : (a + b) * a ^ 2 ≤ a * b * (a + b) := by
    calc
      (a + b) * a ^ 2 = (a * (a + b)) * a := by ring
      _ ≤ (a * (a + b)) * b := (Nat.mul_le_mul_left _ hab)
      _ = a * b * (a + b) := by ring
  constructor
  · refine ⟨4, ?_⟩; change max (b * (a + b) * a) (max ((a + b) * a ^ 2) (b ^ 3)) = _
    rw [show b * (a + b) * a = a * b * (a + b) by ring, ← max_assoc, max_eq_left aa]
  · rintro _ ⟨j, rfl⟩; fin_cases j
    · change max _ _ ≤ max (a * b * (a + b)) (max (b * (a + b) ^ 2) (a ^ 3))
      apply max_le
      · exact le_trans (le_of_eq (by ring)) (le_max_left (a * b * (a + b)) _)
      · exact le_trans ca (le_trans (le_max_left _ _) (le_max_right _ _))
    · change max _ _ ≤ max (a * (a + b) * b) (max ((a + b) * b ^ 2) (a ^ 3))
      apply max_le
      · exact le_trans (le_of_eq (by ring)) (le_max_left (a * (a + b) * b) _)
      · exact le_trans ba (le_trans (le_max_left _ _) (le_max_right _ _))
    · change max _ _ ≤ max ((a + b) * b * a) (max (b * a ^ 2) ((a + b) ^ 3))
      apply max_le
      · exact le_trans (le_of_eq (by ring)) (le_max_left ((a + b) * b * a) _)
      · exact le_trans C (le_trans (le_max_right _ _) (le_max_right _ _))
    · change max _ _ ≤ max ((a + b) * a * b) (max (a * b ^ 2) ((a + b) ^ 3))
      apply max_le
      · exact le_trans (le_of_eq (by ring)) (le_max_left ((a + b) * a * b) _)
      · exact le_trans C (le_trans (le_max_right _ _) (le_max_right _ _))
    · change max _ _ ≤ max (b * (a + b) * a) (max ((a + b) * a ^ 2) (b ^ 3))
      apply max_le
      · exact le_trans (le_of_eq (by ring)) (le_max_left (b * (a + b) * a) _)
      · exact le_trans le_rfl (le_trans (le_max_right _ _) (le_max_right _ _))
    · change max _ _ ≤ max (b * a * (a + b)) (max (a * (a + b) ^ 2) (b ^ 3))
      apply max_le
      · exact le_trans (le_of_eq (by ring)) (le_max_left (b * a * (a + b)) _)
      · exact le_trans le_rfl (le_trans (le_max_right _ _) (le_max_right _ _))

private noncomputable def curve (r : ℝ) : ℝ :=
  max (r / (1 + r) ^ 2) ((r / (1 + r)) ^ 3)

private lemma atPhi : curve φ = (φ⁻¹) ^ 3 := by
  unfold curve; rw [show 1 + φ = φ ^ 2 by
  linarith [goldenRatio_sq]]
  have p := goldenRatio_pos
  rw [show φ / (φ ^ 2) ^ 2 = φ⁻¹ ^ 3 by field_simp, show φ / φ ^ 2 = φ⁻¹ by field_simp,
    max_self]

private lemma strict (r : ℝ) (hr : 1 ≤ r) (hne : r ≠ φ) : (φ⁻¹) ^ 3 < curve r := by
  have B := one_lt_goldenRatio; have p := goldenRatio_pos
  have h : 0 < 1 + r := by linarith
  have c : 0 < 1 + φ := by positivity
  rcases lt_or_gt_of_ne hne with L | G
  · have pp : 0 < (φ - r) * (φ * r - 1) :=
      mul_pos (sub_pos.mpr L) (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) p.le])
    have A : r / (1 + r) ^ 2 > φ / (1 + φ) ^ 2 := by
      apply (div_lt_div_iff₀ (sq_pos_of_pos c) (sq_pos_of_pos h)).mpr; nlinarith only [pp]
    apply lt_of_lt_of_le _ (le_max_left ..); convert A using 1
    rw [show 1 + φ = φ ^ 2 by linarith [goldenRatio_sq]]; field_simp
  · have A : φ / (1 + φ) < r / (1 + r) := by apply (div_lt_div_iff₀ c h).mpr; nlinarith
    apply lt_of_lt_of_le _ (le_max_right ..)
    have e : φ / (1 + φ) = φ⁻¹ := by
      rw [show 1 + φ = φ ^ 2 by linarith [goldenRatio_sq]]
      field_simp
    rw [← e]; gcongr

private noncomputable def ratio (a b : ℕ) : ℝ :=
  max ((a : ℝ) * b * (a + b)) ((b : ℝ) ^ 3) / (a + b) ^ 3

private lemma asCurve (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ratio a b = curve ((b : ℝ) / a) := by
  have A : (0 : ℝ) < a := by exact_mod_cast ha
  have B : (0 : ℝ) < b := by exact_mod_cast hb
  unfold ratio curve; rw [← max_div_div_right (by positivity)]; congr 1 <;> field_simp

private lemma lim :
    Tendsto (fun n => ratio (Nat.fib (n + 1)) (Nat.fib (n + 2))) atTop (𝓝 ((φ⁻¹) ^ 3)) := by
  have eq (n : ℕ) :
    ratio (Nat.fib (n + 1)) (Nat.fib (n + 2)) =
      curve ((Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1)) :=
    asCurve _ _ (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
  simp_rw [eq]; rw [← atPhi]
  have h : ContinuousAt curve φ := by unfold curve; fun_prop (disch := positivity)
  exact h.tendsto.comp (tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 1))

-- Not stated by any declaration here: $abc>b^3$ exactly when $b/a<\varphi$, so the two
-- expressions of the least height switch at $b/a=\varphi$, and $\varphi^{-3}$ is the infimum of
-- the quotient over all admissible pairs.
/--
**The least affine height in an anharmonic orbit.** Embed the thrice-punctured rational line
by $x\mapsto(1:x:1/(x(x-1)))$. Let $H(x)$ be the maximum absolute value of the three
relatively prime integer coordinates of this point. For coprime integers $0<a\le b$ put
$c=a+b$, $x=c/a$, and take the least $H$ among $x,1-x,1/x,1-1/x,1/(1-x),x/(x-1)$.

This least height is $\max(abc,b^3)$, and $\max(abc,b^3)/c^3>\varphi^{-3}$, where
$\varphi=(1+\sqrt5)/2$. Moreover, consecutive Fibonacci numbers $F_{n+1},F_{n+2}$ (with
$F_1=F_2=1$) are coprime, and for $a=F_{n+1}$, $b=F_{n+2}$ the quotient $\max(abc,b^3)/c^3$
tends to $\varphi^{-3}$ as $n\to\infty$.

Source: Alexandru Buium, [Differential algebraic geometry and abc](https://swc-math.github.io/aws/1998/98BuiumLN.pdf#page=5), Lecture 1, p. 5, the embedding of the thrice-punctured line. The exact minimum over its six coordinate changes, the lower bound and the Fibonacci limit are derived here.
-/
public theorem optimal_anharmonic_heights_on_the_thrice_punctured_line :
    let H (z : Fin 3 → ℕ) := max (z 0) (max (z 1) (z 2))
    let R (a b : ℕ) : ℝ := max ((a : ℝ) * b * (a + b)) ((b : ℝ) ^ 3) / (a + b) ^ 3
    (∀ a b : ℕ,
        0 < a →
          a ≤ b →
            a.Coprime b →
              let x : ℚ := ((a + b : ℕ) : ℚ) / a
              let f : Fin 6 → ℚ :=
                ![x, 1 - x, 1 / x, 1 - 1 / x, 1 / (1 - x), x / (x - 1)]
              ∃ z : Fin 6 → Fin 3 → ℕ,
                (∀ i,
                    0 < z i 0 ∧
                      |f i| = (z i 1 : ℚ) / z i 0 ∧
                        |1 / (f i * (f i - 1))| = (z i 2 : ℚ) / z i 0 ∧
                          Nat.gcd (Nat.gcd (z i 0) (z i 1)) (z i 2) = 1) ∧
                  IsLeast (Set.range (fun j => H (z j))) (max (a * b * (a + b)) (b ^ 3)) ∧
                    (φ⁻¹) ^ 3 < R a b) ∧
      (∀ n : ℕ, (Nat.fib (n + 1)).Coprime (Nat.fib (n + 2))) ∧
        Tendsto (fun n => R (Nat.fib (n + 1)) (Nat.fib (n + 2))) atTop (𝓝 ((φ⁻¹) ^ 3)) := by
  intro H R; refine ⟨?_, fun n => Nat.fib_coprime_fib_succ (n + 1), lim⟩
  intro a b ha hab h x f; have hb := lt_of_lt_of_le ha hab
  refine ⟨forms a b, ?_, minVal a b ha hab, ?_⟩
  · intro i; have z := orbitCoord a b ha hb i; refine ⟨z.1, z.2.1, z.2.2, ?_⟩
    have ac : a.Coprime (a + b) := by simpa using h
    have bc : b.Coprime (a + b) := by simpa using h.symm
    fin_cases i <;> apply prim <;>
      first
      | assumption
      | exact ac.symm
      | exact bc.symm
      | exact h.symm
  · change _ < ratio a b; rw [asCurve a b ha hb]; apply strict
    · apply (le_div_iff₀ (by exact_mod_cast ha)).mpr; simpa only [one_mul, Nat.cast_le] using hab
    · have hh := Real.goldenRatio_irrational; intro e; apply hh; refine ⟨(b : ℚ) / a, ?_⟩
      push_cast; exact e


end AnharmonicLineHeights
