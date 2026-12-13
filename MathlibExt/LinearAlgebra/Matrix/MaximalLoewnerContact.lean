/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# A maximal Löwner lower bound through a prescribed vector

This criterion distinguishes strict inequality of the two quadratic forms from equality:
in the equality case, contact requires equality of the matrix actions, not only of their
quadratic values.
-/

open scoped MatrixOrder

namespace Matrix.LoewnerContact

variable {ι : Type*} [Fintype ι]

private abbrev M (ι : Type*) := Matrix ι ι ℝ

private abbrev V (ι : Type*) := ι → ℝ

private lemma kill {P R : M ι} (hr : R.PosSemidef) (hrp : R ≤ P) {v : V ι}
    (hP : P *ᵥ v = 0) : R *ᵥ v = 0 := by
  apply hr.dotProduct_mulVec_zero_iff.mp
  have hi := (Matrix.le_iff.mp hrp).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, hP, zero_sub, dotProduct_neg] at hi
  linarith [hr.dotProduct_mulVec_nonneg v]

private lemma mov {P : M ι} (h : P.IsHermitian) (v w : V ι) :
    (P *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (P *ᵥ w) := by
  rw [dotProduct_comm]; simpa using h.star_dotProduct_mulVec_comm w v

private lemma no_increment {P Q S R : M ι} (hq : Q.PosSemidef)
    (hr : R.PosSemidef) (h₁ : R ≤ P) (h₂ : R ≤ Q + S) (hpq : P * Q = 0) {x : V ι}
    (px : P *ᵥ x = 0) (qx : Q *ᵥ x = 0)
    (se : ∀ y : V ι, ∃ a : ℝ, S *ᵥ (y - a • x) = 0) : R = 0 := by
  have rx := kill hr h₁ px
  -- Subtract a multiple of x to remove the rank-one term without changing R or Q.
  have kq (y : V ι) (hy : Q *ᵥ y = 0) : R *ᵥ y = 0 := by
    obtain ⟨a, ha⟩ := se y
    have hz : (Q + S) *ᵥ (y - a • x) = 0 := by
      rw [add_mulVec, ha, mulVec_sub, mulVec_smul, qx, hy]; simp
    simpa [mulVec_sub, mulVec_smul, rx] using kill hr h₂ hz
  have rq : R * Q = 0 := by
    apply Matrix.mulVec_injective; funext y; rw [zero_mulVec, ← mulVec_mulVec]
    apply kill hr h₁; rw [mulVec_mulVec, hpq, zero_mulVec]
  have qr : Q * R = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_zero, hr.isHermitian.eq,
      hq.isHermitian.eq] using congrArg Matrix.conjTranspose rq
  apply Matrix.mulVec_injective; funext y; rw [zero_mulVec]; apply dotProduct_self_eq_zero.mp
  rw [mov hr.isHermitian]
  have hk := kq (R *ᵥ y) (by rw [mulVec_mulVec, qr, zero_mulVec])
  rw [hk, dotProduct_zero]

private lemma correct (H : M ι) (x : V ι) (h : 0 < x ⬝ᵥ H *ᵥ x ∨ H *ᵥ x = 0) :
    ∃ S : M ι, S.PosSemidef ∧ S *ᵥ x = H *ᵥ x ∧ ∀ y : V ι, ∃ a : ℝ, S *ᵥ (y - a • x) = 0 := by
  rcases h with pos | zero
  · let w := H *ᵥ x
    let q := x ⬝ᵥ w
    have qpos : 0 < q := pos
    have wx : w ⬝ᵥ x = q := dotProduct_comm ..
    let S := q⁻¹ • vecMulVec w w
    have app (v : V ι) : S *ᵥ v = (q⁻¹ * (w ⬝ᵥ v)) • w := by
      rw [show S = q⁻¹ • vecMulVec w w from rfl, smul_mulVec, vecMulVec_mulVec]
      ext i; simp [mul_assoc]
    refine ⟨S, ?_, ?_, ?_⟩
    · have hw : (vecMulVec w w).PosSemidef := by simpa using posSemidef_vecMulVec_self_star w
      exact hw.smul (inv_nonneg.mpr qpos.le)
    · rw [app, wx, inv_mul_cancel₀ qpos.ne', one_smul]
    · intro y; refine ⟨(w ⬝ᵥ y) / q, ?_⟩
      rw [app, dotProduct_sub, dotProduct_smul, wx, smul_eq_mul, div_mul_cancel₀ _ qpos.ne',
        sub_self, mul_zero, zero_smul]
  · exact ⟨0, PosSemidef.zero, by simp [zero], fun y ↦ ⟨0, by simp⟩⟩

private def contact (A B : M ι) (x : V ι) : Prop :=
  ∃ C : M ι, C.IsHermitian ∧ C ≤ A ∧ C ≤ B ∧ C *ᵥ x = A *ᵥ x ∧
    ∀ D : M ι, C ≤ D → D ≤ A → D ≤ B → D = C

private lemma construct (A B : M ι) (ha : A.IsHermitian) (hb : B.IsHermitian) (x : V ι)
    (h : 0 < x ⬝ᵥ (B - A) *ᵥ x ∨ (B - A) *ᵥ x = 0) : contact A B x := by
  classical
  obtain ⟨S, hs, hx, he⟩ := correct (B - A) x h
  let E := B - A - S
  have hE : E.IsHermitian := (hb.sub ha).sub hs.isHermitian
  -- The two spectral parts have orthogonal ranges, including when E is singular.
  let Q := E⁺
  let P := E⁻
  have hqp : Q - P = E := CFC.posPart_sub_negPart E hE
  have hpq : P * Q = 0 := CFC.negPart_mul_posPart E
  have hp : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg E)
  have hq : Q.PosSemidef := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg E)
  have ex : E *ᵥ x = 0 := by dsimp only [E]; rw [sub_mulVec, hx, sub_self]
  have e : Q *ᵥ x = P *ᵥ x := sub_eq_zero.mp (by rw [← sub_mulVec, hqp, ex])
  have px : P *ᵥ x = 0 := by
    apply dotProduct_self_eq_zero.mp
    calc _ = (P *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by rw [e]
         _ = x ⬝ᵥ (P *ᵥ (Q *ᵥ x)) := mov hp.isHermitian _ _
         _ = 0 := by rw [mulVec_mulVec, hpq, zero_mulVec, dotProduct_zero]
  have b : B - (A - P) = Q + S := by
    calc _ = E + P + S := by dsimp only [E]; abel
         _ = _ := by rw [← hqp]; abel
  refine ⟨A - P, ha.sub hp.isHermitian, ?_, ?_, by rw [sub_mulVec, px, sub_zero], ?_⟩
  · exact Matrix.le_iff.mpr (by simpa using hp)
  · exact Matrix.le_iff.mpr (b ▸ hq.add hs)
  · intro D cd da db
    let R := D - (A - P)
    have hr : R.PosSemidef := Matrix.le_iff.mp cd
    have h₁ : R ≤ P := by have h := sub_le_sub_right da (A - P); simpa [R] using h
    have h₂ : R ≤ Q + S := b ▸ sub_le_sub_right db (A - P)
    exact sub_eq_zero.mp (no_increment hq hr h₁ h₂ hpq px (e.trans px) he)

private lemma criterion (A B : M ι) (ha : A.IsHermitian) (hb : B.IsHermitian) (x : V ι) :
    contact A B x ↔ x ⬝ᵥ A *ᵥ x < x ⬝ᵥ B *ᵥ x ∨ A *ᵥ x = B *ᵥ x := by
  constructor
  · rintro ⟨C, _, _, cb, hx, _⟩
    have nonneg := (Matrix.le_iff.mp cb).dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, dotProduct_sub, hx] at nonneg
    rcases lt_or_eq_of_le (sub_nonneg.mp nonneg) with lt | eq
    · exact Or.inl lt
    · have zero : (B - C) *ᵥ x = 0 := (Matrix.le_iff.mp cb).dotProduct_mulVec_zero_iff.mp (by
        simp only [star_trivial, sub_mulVec, dotProduct_sub, hx, ← eq, sub_self])
      rw [sub_mulVec, sub_eq_zero] at zero; exact Or.inr (hx.symm.trans zero.symm)
  · rintro (lt | eq)
    · apply construct A B ha hb x; left
      simpa only [sub_mulVec, dotProduct_sub, sub_pos] using lt
    · exact construct A B ha hb x (Or.inr (by rw [sub_mulVec, eq, sub_self]))

/-- **When a maximal common lower bound agrees with one matrix on a prescribed vector.**

Let $A,B$ be real symmetric matrices and let $x$ be a vector. A maximal common lower bound
$C$ in the Löwner order with $Cx=Ax$ exists if and only if

$$x^\top A x < x^\top B x \quad\text{or}\quad A x=B x.$$

Maximality is among all common lower bounds, not just those that agree with $A$ on $x$:
any $D$ with $C\preceq D\preceq A$ and $D\preceq B$ equals $C$. It does not require that
$C$ be a greatest lower bound or positive semidefinite.

Source: N. Stott, *Maximal lower bounds in the Löwner order*, Proceedings of the American
Mathematical Society (2017), [DOI](https://doi.org/10.1090/proc/13785), read in
[arXiv:1612.05664v1](https://arxiv.org/pdf/1612.05664v1#page=13), Proposition 4.6, p. 13.
The empty index case is proved here. -/
public theorem exists_maximal_lower_bound_mulVec_eq_iff (A B : Matrix ι ι ℝ)
    (ha : A.IsSymm) (hb : B.IsSymm) (x : ι → ℝ) :
    (∃ C : Matrix ι ι ℝ, C.IsSymm ∧ C ≤ A ∧ C ≤ B ∧ C *ᵥ x = A *ᵥ x ∧
      ∀ D : Matrix ι ι ℝ, C ≤ D → D ≤ A → D ≤ B → D = C) ↔
      x ⬝ᵥ A *ᵥ x < x ⬝ᵥ B *ᵥ x ∨ A *ᵥ x = B *ᵥ x := by
  simpa only [contact, isHermitian_iff_isSymm] using
    criterion A B (isHermitian_iff_isSymm.mpr ha) (isHermitian_iff_isSymm.mpr hb) x

end Matrix.LoewnerContact
