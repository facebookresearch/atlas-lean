/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Optimal dilation for a finite smoothness certificate -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FiniteSmoothnessDilation
open Finset

/-- **Audit value at a fixed dilation.** For each inspected strategy profile $i$, record its
social cost $c_i$ and the sum $d_i$ of the costs of unilateral deviations to benchmark
actions. The benchmark has positive cost $b$. At dilation $t=1/(1-\mu)$, the sharp ratio
allowed by these recorded inequalities is the greatest of $[c_i+t(d_i-c_i)]/b$. The audit
certifies only the profiles recorded, and the table is assumed finite and nonempty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.4.5 and Theorem 8.4.7, p. 162,
relate the deviation sum to a smoothness ratio. The finite dilation audit is defined here. -/
def value {I : Type*} [Fintype I] [Nonempty I] (c d : I → ℝ) (b t : ℝ) :=
  univ.sup' univ_nonempty (fun i => (c i + t * (d i - c i)) / b)

private theorem descend {I : Type*} [Finite I] [Nonempty I] (a s : I → ℝ) (top cap : ℝ)
    (pc : 0 < cap) (bounds : ∀ i, a i ≤ top) (act : ∀ i, a i = top → s i < 0) :
    ∃ h ∈ Set.Ioc 0 cap, ∀ i, a i + h * s i<top := by
  classical
  let := Fintype.ofFinite I
  let len := fun i => if a i=top ∨ s i≤0 then cap else min cap ((top - a i) / (2 * s i))
  let h := univ.inf' univ_nonempty len
  obtain ⟨m, _, em⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty len
  change h=len m at em
  have per i : 0 < len i ∧ len i ≤ cap := by
    dsimp [len]; split_ifs with z
    · exact ⟨pc, le_rfl⟩
    · push Not at z; exact ⟨lt_min pc (div_pos (sub_pos.mpr ((bounds i).lt_of_ne z.1))
        (by linarith [z.2])), min_le_left ..⟩
  have hp : 0 < h := em ▸ (per m).1
  refine ⟨h,⟨hp, em ▸ (per m).2⟩, ?_⟩; intro i
  by_cases eq : a i=top
  · nlinarith [mul_neg_of_pos_of_neg hp (act i eq)]
  · have less := (bounds i).lt_of_ne eq; by_cases z : s i ≤ 0
    · linarith [mul_nonpos_of_nonneg_of_nonpos hp.le z]
    · have le : h ≤ len i := inf'_le len (mem_univ _)
      have hh : h ≤ min cap ((top - a i) / (2 * s i)) := by simpa [len, eq, z] using le
      have e := (le_div_iff₀ (by linarith : 0 < 2 * s i)).mp (hh.trans (min_le_right ..)); linarith

/-- **Binding profiles decide the sharp finite smoothness ratio.** On a closed interval
$[L,U]$ of dilations with $1≤L≤U$, a ratio $R$ is feasible at $t$ exactly when it is at
least the audit value: the original parameters are $\mu=1-1/t$ and $\lambda=R/t$.
The ratio here ranges over real upper bounds on the recorded inequalities. A point $t$
minimizes the audit value exactly when a binding profile has $d_i≤c_i$ if $t>L$, and a
binding profile has $d_j≥c_j$ if $t<U$. At an endpoint the outward test is absent; the two
witnesses may coincide. No assertion is made that an equilibrium realizes this ratio.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.4.5 and Theorem 8.4.7, p. 162,
use the cost-minimization smoothness ratio. The optimal finite audit test is proved here. -/
theorem best {I : Type*} [Fintype I] [Nonempty I] (c d : I → ℝ) (b L U t : ℝ)
    (bp : 0 < b) (lo : 1 ≤ L) (ht : t ∈ Set.Icc L U) :
    let V := value c d b; let bind := fun i => (c i + t * (d i - c i)) / b=V t
    (∀ R, (∀ i, d i ≤ (R / t) * b + (1 - 1 / t) * c i) ↔ V t ≤ R) ∧
      ((∀ y ∈ Set.Icc L U, V t ≤ V y) ↔
        (L<t → ∃ i, bind i ∧ d i ≤ c i) ∧ (t<U → ∃ i, bind i ∧ c i ≤ d i)) := by
  classical
  intro V bind
  let a := fun i => (c i + t * (d i - c i)) / b; let s := fun i => (d i - c i) / b
  have base i : a i ≤ V t := le_sup' _ (mem_univ i)
  have rise i y : (c i + y * (d i - c i)) / b=a i + (y - t) * s i := by dsimp [a, s]; ring
  have tp : 0<t := by linarith [ht.1]
  constructor
  · intro R; change _ ↔ univ.sup' univ_nonempty _ ≤ R
    rw [sup'_le_iff]; simp only [mem_univ, true_implies]
    apply forall_congr'; intro i; rw [div_le_iff₀ bp]; constructor
    · intro e; field_simp [tp.ne'] at e; nlinarith
    · intro e; field_simp [tp.ne']; nlinarith
  · constructor
    · intro opt; constructor
      · intro lt; by_contra! no
        have neg i (e : a i=V t) : -s i<0 := by
          have h := no i e; exact neg_neg_of_pos (div_pos (sub_pos.mpr h) bp)
        obtain ⟨h,⟨hp, hc⟩, drop⟩ :=
          descend a (fun i => -s i) (V t) (t - L) (sub_pos.mpr lt) base neg
        have good := opt (t - h) ⟨by linarith, by linarith [ht.2]⟩
        obtain ⟨i, _, eq⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
          (fun i => (c i + (t - h) * (d i - c i)) / b)
        change V (t - h)=_ at eq; rw [eq, rise] at good; linarith [drop i]
      · intro lt; by_contra! no
        have neg i (e : a i=V t) : s i<0 := div_neg_of_neg_of_pos (sub_neg.mpr (no i e)) bp
        obtain ⟨h,⟨hp, hc⟩, drop⟩ := descend a s (V t) (U - t) (sub_pos.mpr lt) base neg
        have good := opt (t + h) ⟨by linarith [ht.1], by linarith⟩
        obtain ⟨i, _, eq⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
          (fun i => (c i + (t + h) * (d i - c i)) / b)
        change V (t + h)=_ at eq; rw [eq, rise] at good; linarith [drop i]
    · rintro ⟨left, right⟩ y hy; rcases lt_trichotomy y t with small|rfl|big
      · obtain ⟨i, e, le⟩ := left (hy.1.trans_lt small); change a i=V t at e
        have bound : (c i + y * (d i - c i)) / b ≤ V y :=
          le_sup' (fun j => (c j + y * (d j - c j)) / b) (mem_univ i)
        rw [rise, e] at bound; linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr small.le)
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) bp.le : s i ≤ 0)]
      · exact le_rfl
      · obtain ⟨i, e, le⟩ := right (big.trans_le hy.2); change a i=V t at e
        have bound : (c i + y * (d i - c i)) / b ≤ V y :=
          le_sup' (fun j => (c j + y * (d j - c j)) / b) (mem_univ i)
        rw [rise, e] at bound; linarith [mul_nonneg (sub_nonneg.mpr big.le)
          (div_nonneg (sub_nonneg.mpr le) bp.le : 0 ≤ s i)]

end MathlibExt.GameTheory.FiniteSmoothnessDilation
