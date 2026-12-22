/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Row observation in a two-row security problem -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ObservedRowCutoff

open Finset

/-- **Guaranteed gain over the safer pure row.** The row player chooses between two
payoff rows $A,B$ over finitely many nonempty columns. Their minima are $a>b$. The row is
revealed with probability $d$ independently of play. The column player then responds to
the actual row; otherwise it responds only to the announced mixing probability $p$ of
row $B$. Relative to $a$, the guarantee is the minimum over columns of affine functions
with intercept $(1-d)(A_j-a)$ and slope $(1-d)(B_j-A_j)+d(b-a)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, defines the safety
value of a mixed strategy. The independent disclosure experiment is defined here. -/
def gain {J : Type*} [Fintype J] [Nonempty J] (A B : J → ℝ) (a b d p : ℝ) :=
  univ.inf' univ_nonempty fun j => (1 - d) * (A j - a) + p * ((1 - d) * (B j - A j) + d * (b - a))

/-- **Sharp disclosure cutoff for choosing the safer row.** Let $a>b$ be the two pure
row floors and $m$ the least $B_j-A_j$ among columns with $A_j=a$. At a disclosure
probability $0≤d≤1$, using only $A$ is optimal exactly when
$d≥\max(0,m)/(\max(0,m)+a-b)$. If the initial slope $(1-d)m+d(b-a)$ is strictly negative,
every positive probability of $B$ is strictly worse. If it is positive, some strictly
positive mixture improves on $A$. Ties between column responses are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 2.2.1, p. 37, describes security
against the minimizing player's response. The observation-rate threshold is proved here. -/
theorem cutoff {J : Type*} [Fintype J] [Nonempty J] (A B : J → ℝ) (a b d : ℝ) (gap : b < a)
    (hd : d ∈ Set.Icc 0 1) (low : ∀ j, a ≤ A j) (bind : J) (hit : A bind = a)
    (slope : ∀ j, A j = a → B bind - a ≤ B j - a) :
    let m := B bind - a; let s := (1 - d) * m + d * (b - a); let G := gain A B a b d
    G 0=0 ∧ ((∀ p ∈ Set.Icc 0 1, G p ≤ 0) ↔ max 0 m / (max 0 m + a - b) ≤ d) ∧
      (s<0 → ∀ p ∈ Set.Ioc 0 1, G p<0) ∧ (0<s → ∃ p ∈ Set.Ioc 0 1, 0<G p) := by
  classical
  intro m s G
  let h := fun j => (1 - d) * (A j - a)
  let k := fun j => (1 - d) * (B j - A j) + d * (b - a)
  have eval (p) : G p=univ.inf' univ_nonempty (fun j => h j + p * k j) := rfl
  have positive (j) : 0 ≤ h j := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr (low j))
  have hb : h bind=0 := by simp [h, hit]
  have kb : k bind=s := by dsimp [k, s, m]; rw [hit]
  have upper p : G p ≤ p * s := by
    rw [eval,← kb,← zero_add (p * k bind),← hb]; apply inf'_le _ (mem_univ bind)
  have improve (sp : 0<s) : ∃ p ∈ Set.Ioc 0 1, 0<G p := by
    have strict : d<1 := by
      by_contra! eq; have e := le_antisymm hd.2 eq; dsimp [s] at sp; rw [e] at sp; linarith
    let v := fun j => if A j=a then 1 else h j / (|k j|+1)
    have vp (j) : 0<v j := by
      dsimp [v]; split_ifs with e
      · norm_num
      · have hj := sub_pos.mpr (lt_of_le_of_ne (low j) (Ne.symm e))
        exact div_pos (mul_pos (sub_pos.mpr strict) hj) (by positivity)
    let p := min 1 (univ.inf' univ_nonempty v) / 2
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty v
    have pp : 0<p := by dsimp [p]; rw [hi]; exact half_pos (lt_min zero_lt_one (vp i))
    have plt (j) : p<v j := by
      have e := min_le_right 1 (univ.inf' univ_nonempty v)
      have f := inf'_le v (mem_univ j); dsimp [p]; linarith [vp j]
    have pc : p ≤ 1 := by dsimp [p]; linarith [min_le_left 1 (univ.inf' univ_nonempty v)]
    refine ⟨p,⟨pp, pc⟩, ?_⟩; rw [eval]; apply (lt_inf'_iff _).2; intro j _
    by_cases e : A j=a
    · have w := mul_le_mul_of_nonneg_left (slope j e) (sub_nonneg.mpr hd.2)
      have sk : s ≤ k j := by dsimp [s, m, k]; rw [e]; linarith
      have pos := mul_pos pp (sp.trans_le sk); linarith [positive j]
    · have lim := plt j; dsimp only [v] at lim; rw [ite_eq_right e] at lim
      have bound := (lt_div_iff₀ (by positivity : 0 < |k j|+1)).1 lim
      have q := mul_le_mul_of_nonneg_left (neg_le_abs (k j)) pp.le; linarith
  have threshold : s ≤ 0 ↔ max 0 m / (max 0 m + a - b) ≤ d := by
    have den : 0<max 0 m + a - b := by linarith [le_max_left 0 m]
    rw [div_le_iff₀ den]; dsimp [s]; rcases le_total m 0 with nn|nn
    · rw [max_eq_left nn]; constructor
      · intro _; nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr gap.le)]
      · intro _; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd.2) nn,
          mul_nonpos_of_nonneg_of_nonpos hd.1 (sub_nonpos.mpr gap.le)]
    · rw [max_eq_right nn]; constructor <;> intro q <;> linarith
  refine ⟨le_antisymm (by simpa using upper 0) ?_,⟨?_, ?_⟩, ?_, improve⟩
  · rw [eval]; apply le_inf'; intro j _; simpa using positive j
  · intro best; apply threshold.mp; by_contra! pos; obtain ⟨p, ok, g⟩ := improve pos
    exact (not_lt_of_ge (best p ⟨ok.1.le, ok.2⟩)) g
  · intro rate p hp
    exact (upper p).trans (mul_nonpos_of_nonneg_of_nonpos hp.1 (threshold.mpr rate))
  · intro neg p hp; exact (upper p).trans_lt (mul_neg_of_pos_of_neg hp.1 neg)

end MathlibExt.GameTheory.ObservedRowCutoff
