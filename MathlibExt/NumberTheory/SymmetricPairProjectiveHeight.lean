/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Multiplicative height of a symmetric pair of projective points

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV Lemma 4.2.
-/

namespace Height
open Finset

private lemma primitive_nonzero {n : ℕ} {v : Fin n → ℤ} (h : univ.gcd v = 1)
    (p : ℕ) (hp : p.Prime) : ¬∀ i, (v i : ZMod p) = 0 := by
  intro H; have dvd : (p:ℤ) ∣ univ.gcd v :=
    dvd_gcd fun i _ => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (H i)
  rw [h] at dvd; exact hp.not_dvd_one (by exact_mod_cast dvd)

private lemma primitive_triple {a b c d : ℤ} (h : univ.gcd ![a, b] = 1) (k : univ.gcd ![c, d] = 1) :
    univ.gcd ![a*c,a*d+b*c,b*d]=1 := by
  let v := ![a*c,a*d+b*c,b*d]; let g := univ.gcd v
  have hg : 0≤g := Int.finsetGcd_nonneg
  suffices g.natAbs=1 by change g=1; omega
  by_contra H; obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd H; let : Fact p.Prime := ⟨hp⟩
  have pd : (p:ℤ)∣g := Int.natCast_dvd.mpr hd
  have all (i : Fin 3) : (v i:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    (pd.trans (gcd_dvd (mem_univ i)))
  have nz (u w : ℤ) (hu : univ.gcd ![u,w]=1) : (u:ZMod p)≠0 ∨ (w:ZMod p)≠0 := by
    by_contra! e; exact primitive_nonzero hu p hp (by intro i; fin_cases i <;> simp [e])
  have ac : (a:ZMod p)*c=0 := by simpa [v] using all 0
  have abcd : (a:ZMod p)*d+b*c=0 := by simpa [v] using all 1
  have bd : (b:ZMod p)*d=0 := by simpa [v] using all 2
  have H1 := nz a b h; have H2 := nz c d k
  rcases mul_eq_zero.mp ac with ha|hc <;> rcases mul_eq_zero.mp bd with hb|hd <;> simp_all

private lemma bounds (a b c d : ℤ) :
    let M := max |a*c| (max |a*d+b*c| |b*d|)
    let P := max |a| |b| * max |c| |d|
    P ≤ 2*M ∧ M ≤ 2*P := by
  intro M P
  have ac : |a*c| ≤ M := le_max_left ..
  have bd : |b*d| ≤ M := (le_max_right ..).trans (le_max_right ..)
  have mid : |a*d+b*c| ≤ M := (le_max_left ..).trans (le_max_right ..)
  have pos : 0 ≤ M := (abs_nonneg _).trans ac
  have prod : |a*d| * |b*c| ≤ M*M := by
    calc _ = |a*c| * |b*d| := by simp only [abs_mul]; ring
         _ ≤ _ := mul_le_mul ac bd (abs_nonneg _) pos
  have cross (u v : ℤ) (h : |u+v| ≤ M) (eq : |u| * |v| ≤ M*M) : |u| ≤ 2*M := by
    by_contra! n
    have tri : |u| ≤ |u+v| + |v| := by simpa using abs_sub (u+v) v
    have tv : M < |v| := by omega
    have tu : M < |u| := by omega
    have pp := mul_pos (sub_pos.mpr tu) (sub_pos.mpr tv)
    nlinarith [mul_nonneg pos (sub_pos.mpr tu).le,mul_nonneg pos (sub_pos.mpr tv).le]
  have ad := cross (a*d) (b*c) mid prod
  have bc := cross (b*c) (a*d) (by rwa [add_comm]) (by rwa [mul_comm])
  have hP : P = max (max |a*c| |a*d|) (max |b*c| |b*d|) := by
    dsimp [P]; rw [max_mul_of_nonneg _ _ (by positivity),mul_max_of_nonneg _ _ (abs_nonneg _),
      mul_max_of_nonneg _ _ (abs_nonneg _)]; simp only [abs_mul]
  rw [hP]; dsimp [M] at *; constructor
  · simp only [max_le_iff]; omega
  · have tri := abs_add_le (a*d) (b*c); omega

private lemma sup2 (a b : ℤ) : (⨆ i : Fin 2, |(![a, b] i)|) = max |a| |b| := by
  apply le_antisymm
  · apply ciSup_le; intro i; fin_cases i <;> simp
  · exact max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl)
private lemma sup3 (a b c : ℤ) : (⨆ i : Fin 3, |(![a,b,c] i)|) = max |a| (max |b| |c|) := by
  apply le_antisymm
  · apply ciSup_le; intro i; fin_cases i <;> simp
  · exact max_le (Finite.le_ciSup_of_le 0 le_rfl)
      (max_le (Finite.le_ciSup_of_le 1 le_rfl) (Finite.le_ciSup_of_le 2 le_rfl))

/-- **Height of the symmetric pair of two rational projective points.**
For primitive integer coordinates $P=(a:b)$ and $Q=(c:d)$, the triple
$R=(ac:ad+bc:bd)$ is primitive. Its multiplicative projective height satisfies
$H(P)H(Q)/2\le H(R)\le 2H(P)H(Q)$. Heights are evaluated on rational homogeneous
coordinate vectors, so they are unchanged by rescaling a nonzero vector.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), 2021, IV Lemma 4.2, pp. 122–123, including the primitivity calculation in its proof. -/
public theorem symmetric_pair_projective_height_bounds (a b c d : ℤ)
    (hu : univ.gcd ![a, b] = 1) (hv : univ.gcd ![c, d] = 1) :
    let u := ![a, b]; let v := ![c, d]; let w := ![a*c,a*d+b*c,b*d]
    let P := mulHeight (((↑) : ℤ → ℚ) ∘ u); let Q := mulHeight (((↑) : ℤ → ℚ) ∘ v)
    let R := mulHeight (((↑) : ℤ → ℚ) ∘ w)
    univ.gcd w = 1 ∧ P*Q/2 ≤ R ∧ R ≤ 2*P*Q := by
  dsimp only
  have hw := primitive_triple hu hv
  refine ⟨hw,?_⟩
  rw [Rat.mulHeight_eq_max_abs_of_gcd_eq_one hu,Rat.mulHeight_eq_max_abs_of_gcd_eq_one hv,
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one hw,sup2,sup2,sup3]
  have ⟨low,up⟩ := bounds a b c d
  constructor
  · rw [div_le_iff₀ (by norm_num)]; rw [mul_comm _ (2:ℝ)]; exact_mod_cast low
  · rw [mul_assoc]; exact_mod_cast up

end Height
