/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Sharp asymmetric rounding of a two-row security mixture -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AsymmetricGridMixtures

open Finset

/-- **Security of a binary mixture.** In a two-row zero-sum game with finitely many nonempty
column choices, write $a_j$ for the payoff at probability zero of the second row and $s_j$
for the payoff increase from zero to one. Security at probability $x$ is the least of the
numbers $a_j+s_jx$. The formula also defines the affine envelope outside the unit interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, defines mixed security.
This two-row notation is defined here. -/
def security {J : Type*} [Fintype J] [Nonempty J] (a s : J → ℝ) (x : ℝ) :=
  univ.inf' univ_nonempty (fun j => a j + s j * x)

private theorem le_sec {J : Type*} [Fintype J] [Nonempty J] (a s : J → ℝ) (x z : ℝ) :
    z ≤ security a s x ↔ ∀ j, z ≤ a j + s j * x := by simp [security, Finset.le_inf'_iff]

private theorem col {J : Type*} [Fintype J] [Nonempty J] (a s : J → ℝ) (x : ℝ) (j : J) :
    security a s x ≤ a j + s j * x := inf'_le _ (mem_univ j)

/-- **Only the two bracketing permitted mixtures are needed.** Suppose $p$ maximizes
security on the unit interval. A permitted set of mixing probabilities contains $L≤p≤R$
and has no other member strictly between $L$ and $R$. Its greatest security is the larger
of the two endpoint securities. The permitted set may be nonuniform or infinite and equal
endpoints are allowed. Only feasible probabilities are compared.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 2.3.1, p. 37, gives the unrestricted mixed
value. The bracket reduction is proved here. -/
theorem bracket {J : Type*} [Fintype J] [Nonempty J] (a s : J → ℝ) (G : Set ℝ) (L p R : ℝ)
    (left : L ≤ p) (right : p ≤ R) (lmem : L ∈ G) (rmem : R ∈ G)
    (gap : ∀ x ∈ G, x ≤ L ∨ R ≤ x) (best : ∀ x ∈ G, security a s x ≤ security a s p) :
    IsGreatest (security a s '' G) (max (security a s L) (security a s R)) := by
  constructor
  · rcases le_total (security a s L) (security a s R) with h | h
    · exact ⟨R, rmem, (max_eq_right h).symm⟩
    · exact ⟨L, lmem, (max_eq_left h).symm⟩
  · rintro _ ⟨x, hx, rfl⟩; rcases gap x hx with h | h
    · apply le_trans _ (le_max_left ..); apply (le_sec ..).2; intro j
      rcases le_total 0 (s j) with pos|neg
      · linarith [col a s x j, mul_le_mul_of_nonneg_left h pos]
      · linarith [best x hx, col a s p j, mul_le_mul_of_nonpos_left left neg]
    · apply le_trans _ (le_max_right ..); apply (le_sec ..).2; intro j
      rcases le_total 0 (s j) with pos|neg
      · linarith [best x hx, col a s p j, mul_le_mul_of_nonneg_left right pos]
      · linarith [col a s x j, mul_le_mul_of_nonpos_left h neg]

/-- **Sharp loss from asymmetric column slopes.** If column slopes lie in $[-d,u]$ with
$u,d>0$, the loss from replacing a mixture $p∈[L,R]$ by the better endpoint is at most
$\min(u(p-L),d(R-p))$. The uniform cell bound is $ud(R-L)/(u+d)$. In an interior cell,
two affine payoff columns can attain this bound; the maximizing mixture is then at fraction
$d/(u+d)$ of the way from $L$ to $R$. These are interpolation statements for the envelope;
for a probability grid take $0≤L≤R≤1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1 and Theorem 2.3.1, p. 37,
concern mixed security in matrix games. The asymmetric cell bound and sharpness are proved here. -/
theorem cell {J : Type*} [Fintype J] [Nonempty J] (a s : J → ℝ) (L p R u d : ℝ)
    (hp : p ∈ Set.Icc L R) (hu : 0 < u) (hd : 0 < d) (slopes : ∀ j, s j ∈ Set.Icc (-d) u) :
    let E := security a s p - max (security a s L) (security a s R)
    E ≤ min (u * (p - L)) (d * (R - p)) ∧
      min (u * (p - L)) (d * (R - p)) ≤ u * d * (R - L) / (u + d) := by
  intro E
  have l : security a s p - u * (p - L) ≤ security a s L := by
    apply (le_sec ..).2; intro j; nlinarith [col a s p j,
      mul_le_mul_of_nonneg_right (slopes j).2 (sub_nonneg.mpr hp.1)]
  have r : security a s p - d * (R - p) ≤ security a s R := by
    apply (le_sec ..).2; intro j; nlinarith [col a s p j,
      mul_le_mul_of_nonneg_right (slopes j).1 (sub_nonneg.mpr hp.2)]
  refine ⟨le_min (by dsimp [E]; linarith [le_max_left (security a s L) (security a s R)])
    (by dsimp [E]; linarith [le_max_right (security a s L) (security a s R)]), ?_⟩
  apply (le_div_iff₀ (add_pos hu hd)).2
  have p₁ := mul_le_mul_of_nonneg_right (min_le_left (u * (p - L)) (d * (R - p))) hd.le
  have p₂ := mul_le_mul_of_nonneg_right (min_le_right (u * (p - L)) (d * (R - p))) hu.le
  linarith

/-- **Two-column equality family.** For any $L≤R$ and $u,d>0$ there is a two-column
affine payoff table with slopes $u,-d$ and an optimal mixture between the endpoints whose
security exceeds both endpoint securities by $ud(R-L)/(u+d)$. If the cell degenerates, the
attained difference is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, gives mixed security.
The extremal two-column construction is proved here. -/
theorem sharp (L R u d : ℝ) (lr : L ≤ R) (hu : 0 < u) (hd : 0 < d) :
    ∃ p ∈ Set.Icc L R, ∃ a s : Bool → ℝ, s false=u ∧ s true = -d ∧
      (∀ x, security a s x ≤ security a s p) ∧
      security a s p - max (security a s L) (security a s R)
        = u * d * (R - L) / (u + d) := by
  let p := (u * L + d * R) / (u + d); have dn := add_pos hu hd
  have id : p * (u + d)=u * L + d * R := div_mul_cancel₀ _ dn.ne'
  have l : L ≤ p := (le_div_iff₀ dn).2 (by nlinarith [mul_le_mul_of_nonneg_left lr hd.le])
  have r : p ≤ R := (div_le_iff₀ dn).2 (by nlinarith [mul_le_mul_of_nonneg_left lr hu.le])
  let a := fun b : Bool => if b then d * p else -u * p
  let s := fun b : Bool => if b then -d else u
  have eq (x : ℝ) : security a s x = min (u * (x - p)) (d * (p - x)) := by
    apply le_antisymm
    · apply le_min
      · exact (col a s x false).trans_eq (by dsimp [a, s]; ring)
      · exact (col a s x true).trans_eq (by dsimp [a, s]; ring)
    · apply (le_sec ..).2; intro b; cases b
      · exact (min_le_left ..).trans_eq (by dsimp [a, s]; ring)
      · exact (min_le_right ..).trans_eq (by dsimp [a, s]; ring)
  refine ⟨p,⟨l, r⟩, a, s, rfl, rfl, ?_, ?_⟩
  · intro x; rw [eq, eq]; simp only [sub_self, mul_zero, min_self, min_le_iff]
    rcases le_total x p with h | h
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr h))
    · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h))
  · rw [eq, eq, eq]; simp only [sub_self, mul_zero, min_self, zero_sub]
    have bal : u * (L - p)=d * (p - R) := by linarith
    have lu := mul_nonneg hu.le (sub_nonneg.mpr l); have ld := mul_nonneg hd.le (sub_nonneg.mpr l)
    have ru := mul_nonneg hu.le (sub_nonneg.mpr r); have rd := mul_nonneg hd.le (sub_nonneg.mpr r)
    rw [min_eq_left (by linarith : u * (L - p) ≤ d * (p - L)),
      min_eq_right (by linarith : d * (p - R) ≤ u * (R - p)), bal, max_self]
    apply (eq_div_iff dn.ne').2; linear_combination -d * id

end MathlibExt.GameTheory.AsymmetricGridMixtures
