/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.RingTheory.Polynomial.MulModLinear
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Determinant of multiplication modulo monic equals resultant
-/

@[expose] public section

open Polynomial

variable {k : Type*} [CommRing k] [Nontrivial k]

namespace Polynomial

private noncomputable def psiMap (f : k[X]) (m : ℕ) :
    degreeLT k f.natDegree × degreeLT k m →ₗ[k] degreeLT k (f.natDegree + m) :=
  sylvesterMap f (1 : k[X]) (m := f.natDegree) (n := m) le_rfl (by simp)

private noncomputable def sMap (f q : k[X]) :
    degreeLT k f.natDegree × degreeLT k q.natDegree →ₗ[k]
      degreeLT k (f.natDegree + q.natDegree) :=
  sylvesterMap f q le_rfl le_rfl

private theorem mem_degreeLT_modByMonic (f : k[X]) (hf : Monic f) (p : k[X]) :
    p %ₘ f ∈ degreeLT k f.natDegree := by
  rw [mem_degreeLT]
  have h : degree (p %ₘ f) < degree f := degree_modByMonic_lt p hf
  rwa [degree_eq_natDegree hf.ne_zero] at h

private theorem mem_degreeLT_divByMonic_of_mem_add (f : k[X]) (hf : Monic f) {m : ℕ}
    {p : k[X]} (hp : p ∈ degreeLT k (f.natDegree + m)) :
    p /ₘ f ∈ degreeLT k m := by
  rw [mem_degreeLT] at hp ⊢
  by_cases hq0 : p /ₘ f = 0
  · rw [hq0]
    exact bot_lt_iff_ne_bot.mpr WithBot.coe_ne_bot
  · have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, zero_divByMonic] at hq0
      exact hq0 rfl
    have h_deg_f_le : degree f ≤ degree p := by
      by_contra hlt
      rw [not_le] at hlt
      have : p /ₘ f = 0 := (divByMonic_eq_zero_iff hf).mpr hlt
      exact hq0 this
    have h_nat_le : f.natDegree ≤ p.natDegree :=
      natDegree_le_natDegree h_deg_f_le
    have h_nat_lt : p.natDegree < f.natDegree + m := by
      have hp' : degree p < ((f.natDegree + m : ℕ) : WithBot ℕ) := hp
      rw [degree_eq_natDegree hp0] at hp'
      exact_mod_cast hp'
    have h_eq : (p /ₘ f).natDegree = p.natDegree - f.natDegree :=
      natDegree_divByMonic p hf
    rw [degree_eq_natDegree hq0, h_eq]
    have : p.natDegree - f.natDegree < m := by omega
    exact_mod_cast this

private theorem psiMap_surjective (f : k[X]) (hf : Monic f) (m : ℕ) :
    Function.Surjective (psiMap f m) := by
  intro h
  have hp : (h : k[X]) ∈ degreeLT k (f.natDegree + m) := h.property
  let r : degreeLT k f.natDegree := ⟨(h : k[X]) %ₘ f, mem_degreeLT_modByMonic f hf _⟩
  let s : degreeLT k m := ⟨(h : k[X]) /ₘ f, mem_degreeLT_divByMonic_of_mem_add f hf hp⟩
  use (r, s)
  have h_add : (h : k[X]) %ₘ f + f * ((h : k[X]) /ₘ f) = (h : k[X]) := modByMonic_add_div _ _
  have h_eq : f * ((h : k[X]) /ₘ f) + (h : k[X]) %ₘ f = (h : k[X]) := by
    rw [add_comm]; exact h_add
  apply Subtype.ext
  dsimp [psiMap, sylvesterMap]
  simp only [one_mul]
  exact h_eq

private theorem psiMap_injective (f : k[X]) (hf : Monic f) (m : ℕ) :
    Function.Injective (psiMap f m) := by
  intro a b hab
  have h_eq : ((psiMap f m a : degreeLT k _) : k[X]) =
      ((psiMap f m b : degreeLT k _) : k[X]) := by rw [hab]
  dsimp [psiMap, sylvesterMap] at h_eq
  simp only [one_mul] at h_eq
  have h_sum : (a.1 : k[X]) + f * (a.2 : k[X]) = (b.1 : k[X]) + f * (b.2 : k[X]) := by
    rw [add_comm (a.1 : k[X]), add_comm (b.1 : k[X])]; exact h_eq
  have h_deg_a1 : degree (a.1 : k[X]) < degree f := by
    rw [degree_eq_natDegree hf.ne_zero]; exact mem_degreeLT.mp a.1.property
  have h_deg_b1 : degree (b.1 : k[X]) < degree f := by
    rw [degree_eq_natDegree hf.ne_zero]; exact mem_degreeLT.mp b.1.property
  have h_zero : (a.1 : k[X]) - (b.1 : k[X]) + f * ((a.2 : k[X]) - (b.2 : k[X])) = 0 := by
    have : (a.1 : k[X]) + f * (a.2 : k[X]) - ((b.1 : k[X]) + f * (b.2 : k[X])) = 0 := by
      rw [h_sum, sub_self]
    simp only [mul_sub] at this ⊢
    linear_combination this
  have h_deg_sub : degree ((a.1 : k[X]) - (b.1 : k[X])) < degree f := by
    calc degree ((a.1 : k[X]) - (b.1 : k[X]))
        ≤ max (degree (a.1 : k[X])) (degree (b.1 : k[X])) := degree_sub_le _ _
      _ < degree f := max_lt h_deg_a1 h_deg_b1
  have h_pair : (0 : k[X]) /ₘ f = (a.2 : k[X]) - (b.2 : k[X]) ∧
      (0 : k[X]) %ₘ f = (a.1 : k[X]) - (b.1 : k[X]) := by
    have h_and : (a.1 : k[X]) - (b.1 : k[X]) + f * ((a.2 : k[X]) - (b.2 : k[X])) = (0 : k[X]) ∧
        degree ((a.1 : k[X]) - (b.1 : k[X])) < degree f := ⟨h_zero, h_deg_sub⟩
    exact div_modByMonic_unique _ _ hf h_and
  have h_eq1 : (a.1 : k[X]) - (b.1 : k[X]) = 0 := by
    rw [← h_pair.2, zero_modByMonic]
  have h_eq2 : (a.2 : k[X]) - (b.2 : k[X]) = 0 := by
    rw [← h_pair.1, zero_divByMonic]
  have ha1 : a.1 = b.1 := Subtype.ext (sub_eq_zero.mp h_eq1)
  have ha2 : a.2 = b.2 := Subtype.ext (sub_eq_zero.mp h_eq2)
  exact Prod.ext ha1 ha2

private noncomputable def psiEquiv (f : k[X]) (hf : Monic f) (m : ℕ) :
    (degreeLT k f.natDegree × degreeLT k m) ≃ₗ[k] degreeLT k (f.natDegree + m) :=
  LinearEquiv.ofBijective (psiMap f m) ⟨psiMap_injective f hf m, psiMap_surjective f hf m⟩

omit [Nontrivial k] in
private theorem psi_det_one (f : k[X]) (hf : Monic f) (m : ℕ) :
    (sylvester f 1 f.natDegree m).det = 1 := by
  have h : resultant f 1 f.natDegree m = (sylvester f 1 f.natDegree m).det := rfl
  rw [← h, resultant_one_right, hf.coeff_natDegree, one_pow]

omit [Nontrivial k] in
private theorem psi_toMatrix_det_one (f : k[X]) (hf : Monic f) (m : ℕ) :
    ((psiMap f m).toMatrix
      (degreeLT.basisProd k f.natDegree m)
      (degreeLT.basis k (f.natDegree + m))).det = 1 := by
  have hmat : (psiMap f m).toMatrix
      (degreeLT.basisProd k f.natDegree m)
      (degreeLT.basis k (f.natDegree + m)) = sylvester f 1 f.natDegree m :=
    toMatrix_sylvesterMap' f 1 le_rfl (by simp)
  rw [hmat, psi_det_one f hf m]

omit [Nontrivial k] in
private theorem sMap_toMatrix (f q : k[X]) :
    (sMap f q).toMatrix
      (degreeLT.basisProd k f.natDegree q.natDegree)
      (degreeLT.basis k (f.natDegree + q.natDegree)) =
      sylvester f q f.natDegree q.natDegree :=
  toMatrix_sylvesterMap' f q le_rfl le_rfl

private noncomputable def bMap (f : k[X]) (hf : Monic f) (q : k[X]) :
    (degreeLT k f.natDegree × degreeLT k q.natDegree) →ₗ[k]
      (degreeLT k f.natDegree × degreeLT k q.natDegree) :=
  (psiEquiv f hf q.natDegree).symm.toLinearMap.comp (sMap f q)

private theorem bMap_zero_snd (f : k[X]) (hf : Monic f) (q : k[X])
    (s : degreeLT k q.natDegree) :
    bMap f hf q (0, s) = (0, s) := by
  have h_eq : psiMap f q.natDegree (0, s) = sMap f q (0, s) := by
    apply Subtype.ext
    dsimp [psiMap, sMap, sylvesterMap]
    simp
  have h_equiv : psiEquiv f hf q.natDegree (0, s) = sMap f q (0, s) := by
    calc psiEquiv f hf q.natDegree (0, s)
        = psiMap f q.natDegree (0, s) := rfl
      _ = sMap f q (0, s) := h_eq
  dsimp [bMap]
  rw [← h_equiv]
  exact (psiEquiv f hf q.natDegree).symm_apply_apply (0, s)

omit [Nontrivial k] in
private theorem mem_degreeLT_mul_of_lt (f q : k[X]) (p : degreeLT k f.natDegree) :
    q * (p : k[X]) ∈ degreeLT k (f.natDegree + q.natDegree) := by
  rw [mem_degreeLT]
  by_cases hp0 : (p : k[X]) = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · simp [hq0]
  · have h_deg_p_lt : (p : k[X]).natDegree < f.natDegree := by
      have : degree (p : k[X]) < (f.natDegree : WithBot ℕ) := by
        have := p.property; rwa [mem_degreeLT] at this
      rw [degree_eq_natDegree hp0] at this
      exact_mod_cast this
    have h_deg_q_eq : degree q = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq0
    have h_deg_p_eq : degree (p : k[X]) = ((p : k[X]).natDegree : WithBot ℕ) :=
      degree_eq_natDegree hp0
    have h_le : q.natDegree + (p : k[X]).natDegree < f.natDegree + q.natDegree := by omega
    calc degree (q * (p : k[X]))
        ≤ degree q + degree (p : k[X]) := degree_mul_le q (p : k[X])
      _ = ((q.natDegree + (p : k[X]).natDegree : ℕ) : WithBot ℕ) := by
          rw [h_deg_q_eq, h_deg_p_eq, ← Nat.cast_add]
      _ < ((f.natDegree + q.natDegree : ℕ) : WithBot ℕ) := by
          exact_mod_cast h_le

private noncomputable def correctionMap (f : k[X]) (hf : Monic f) (q : k[X]) :
    degreeLT k f.natDegree →ₗ[k] degreeLT k q.natDegree :=
  (LinearMap.snd k _ _).comp ((bMap f hf q).comp (LinearMap.inl k _ _))

private theorem bMap_fst_eq_mulMod (f : k[X]) (hf : Monic f) (q : k[X])
    (p : degreeLT k f.natDegree) :
    (bMap f hf q (p, 0)).1 = mulModLinear f hf q p := by
  let r : degreeLT k f.natDegree :=
    ⟨(q * (p : k[X])) %ₘ f, mem_degreeLT_modByMonic f hf _⟩
  let c : degreeLT k q.natDegree :=
    ⟨(q * (p : k[X])) /ₘ f,
      mem_degreeLT_divByMonic_of_mem_add f hf (mem_degreeLT_mul_of_lt f q p)⟩
  have h_psi : psiMap f q.natDegree (r, c) = sMap f q (p, 0) := by
    apply Subtype.ext
    dsimp [r, c, psiMap, sMap, sylvesterMap]
    simp only [one_mul, mul_zero, zero_add]
    have h_add : (q * (p : k[X])) %ₘ f + f * ((q * (p : k[X])) /ₘ f) = q * (p : k[X]) :=
      modByMonic_add_div _ _
    have h_eq : f * ((q * (p : k[X])) /ₘ f) + (q * (p : k[X])) %ₘ f = q * (p : k[X]) := by
      rw [add_comm]; exact h_add
    exact h_eq
  have h_equiv : psiEquiv f hf q.natDegree (r, c) = sMap f q (p, 0) := by
    calc psiEquiv f hf q.natDegree (r, c)
        = psiMap f q.natDegree (r, c) := rfl
      _ = sMap f q (p, 0) := h_psi
  have h_B : bMap f hf q (p, 0) = (r, c) := by
    dsimp [bMap]
    rw [← h_equiv]
    exact (psiEquiv f hf q.natDegree).symm_apply_apply (r, c)
  have h_r_eq : r = mulModLinear f hf q p := by
    apply Subtype.ext
    rfl
  calc (bMap f hf q (p, 0)).1 = (r, c).1 := by rw [h_B]
    _ = r := rfl
    _ = mulModLinear f hf q p := h_r_eq

private theorem toMatrix_B_prod_eq_fromBlocks (f : k[X]) (hf : Monic f) (q : k[X]) :
    let n := f.natDegree
    let m := q.natDegree
    let b1 := degreeLT.basis k n
    let b2 := degreeLT.basis k m
    let bProd := b1.prod b2
    (bMap f hf q).toMatrix bProd bProd =
      Matrix.fromBlocks ((mulModLinear f hf q).toMatrix b1 b1)
        0 ((correctionMap f hf q).toMatrix b1 b2) 1 := by
  intro n m b1 b2 bProd
  have h_inl : ∀ j1, bProd (Sum.inl j1) = (b1 j1, 0) := fun j1 => by
    apply Prod.ext
    · exact Module.Basis.prod_apply_inl_fst (b := b1) (b' := b2) j1
    · exact Module.Basis.prod_apply_inl_snd (b := b1) (b' := b2) j1
  have h_inr : ∀ j2, bProd (Sum.inr j2) = ((0 : degreeLT k n), b2 j2) := fun j2 => by
    apply Prod.ext
    · exact Module.Basis.prod_apply_inr_fst (b := b1) (b' := b2) j2
    · exact Module.Basis.prod_apply_inr_snd (b := b1) (b' := b2) j2
  ext (i1 | i2) (j1 | j2)
  · calc ((bMap f hf q).toMatrix bProd bProd) (Sum.inl i1) (Sum.inl j1)
        = bProd.repr (bMap f hf q (bProd (Sum.inl j1))) (Sum.inl i1) := by
          rw [LinearMap.toMatrix_apply]
      _ = bProd.repr (bMap f hf q (b1 j1, 0)) (Sum.inl i1) := by rw [h_inl]
      _ = b1.repr (mulModLinear f hf q (b1 j1)) i1 := by
          rw [Module.Basis.prod_repr_inl, bMap_fst_eq_mulMod f hf q _]
      _ = ((mulModLinear f hf q).toMatrix b1 b1) i1 j1 := by
          rw [LinearMap.toMatrix_apply]
      _ = (Matrix.fromBlocks ((mulModLinear f hf q).toMatrix b1 b1)
            0 ((correctionMap f hf q).toMatrix b1 b2) 1) (Sum.inl i1) (Sum.inl j1) := by
          simp [Matrix.fromBlocks]
  · calc ((bMap f hf q).toMatrix bProd bProd) (Sum.inl i1) (Sum.inr j2)
        = bProd.repr (bMap f hf q (bProd (Sum.inr j2))) (Sum.inl i1) := by
          rw [LinearMap.toMatrix_apply]
      _ = bProd.repr ((0 : degreeLT k n), b2 j2) (Sum.inl i1) := by
          rw [h_inr, bMap_zero_snd]
      _ = 0 := by
          rw [Module.Basis.prod_repr_inl]; simp
      _ = (Matrix.fromBlocks ((mulModLinear f hf q).toMatrix b1 b1)
            0 ((correctionMap f hf q).toMatrix b1 b2) 1) (Sum.inl i1) (Sum.inr j2) := by
          simp [Matrix.fromBlocks]
  · have h_corr : correctionMap f hf q (b1 j1) = (bMap f hf q (b1 j1, 0)).2 := rfl
    calc ((bMap f hf q).toMatrix bProd bProd) (Sum.inr i2) (Sum.inl j1)
        = bProd.repr (bMap f hf q (bProd (Sum.inl j1))) (Sum.inr i2) := by
          rw [LinearMap.toMatrix_apply]
      _ = bProd.repr (bMap f hf q (b1 j1, 0)) (Sum.inr i2) := by rw [h_inl]
      _ = b2.repr (bMap f hf q (b1 j1, 0)).2 i2 := by
          rw [Module.Basis.prod_repr_inr]
      _ = b2.repr (correctionMap f hf q (b1 j1)) i2 := by
          rw [h_corr]
      _ = ((correctionMap f hf q).toMatrix b1 b2) i2 j1 := by
          rw [LinearMap.toMatrix_apply]
      _ = (Matrix.fromBlocks ((mulModLinear f hf q).toMatrix b1 b1)
            0 ((correctionMap f hf q).toMatrix b1 b2) 1) (Sum.inr i2) (Sum.inl j1) := by
          simp [Matrix.fromBlocks]
  · calc ((bMap f hf q).toMatrix bProd bProd) (Sum.inr i2) (Sum.inr j2)
        = bProd.repr (bMap f hf q (bProd (Sum.inr j2))) (Sum.inr i2) := by
          rw [LinearMap.toMatrix_apply]
      _ = bProd.repr ((0 : degreeLT k n), b2 j2) (Sum.inr i2) := by
          rw [h_inr, bMap_zero_snd]
      _ = b2.repr (b2 j2) i2 := by rw [Module.Basis.prod_repr_inr]
      _ = (1 : Matrix (Fin m) (Fin m) k) i2 j2 := by
          rw [Module.Basis.repr_self, Finsupp.single_apply]
          by_cases heq : i2 = j2
          · subst heq; simp
          · simp [heq, Ne.symm heq]
      _ = (Matrix.fromBlocks ((mulModLinear f hf q).toMatrix b1 b1)
            0 ((correctionMap f hf q).toMatrix b1 b2) 1) (Sum.inr i2) (Sum.inr j2) := by
          simp [Matrix.fromBlocks]

private theorem det_B_eq_det_mulMod (f : k[X]) (hf : Monic f) (q : k[X]) :
    LinearMap.det (bMap f hf q) = LinearMap.det (mulModLinear f hf q) := by
  let n := f.natDegree
  let m := q.natDegree
  let b1 := degreeLT.basis k n
  let b2 := degreeLT.basis k m
  let bProd := b1.prod b2
  have hB_mat := toMatrix_B_prod_eq_fromBlocks f hf q
  dsimp at hB_mat
  have h_det_B : LinearMap.det (bMap f hf q) =
      ((bMap f hf q).toMatrix bProd bProd).det := by
    rw [← LinearMap.det_toMatrix bProd]
  have h_det_mul :
      ((mulModLinear f hf q).toMatrix b1 b1).det =
        LinearMap.det (mulModLinear f hf q) := by
    rw [LinearMap.det_toMatrix b1]
  rw [h_det_B, hB_mat, Matrix.det_fromBlocks_zero₁₂, h_det_mul, Matrix.det_one]
  simp [mul_one]

/-- Determinant of multiplication modulo a monic polynomial equals its resultant. -/
theorem det_mulModLinear_eq_resultant (f : k[X]) (hf : Monic f) (q : k[X]) :
    LinearMap.det (mulModLinear f hf q) = resultant f q := by
  let b1 := degreeLT.basis k f.natDegree
  let b2 := degreeLT.basis k q.natDegree
  let bProdFin := degreeLT.basisProd k f.natDegree q.natDegree
  let b_sum := degreeLT.basis k (f.natDegree + q.natDegree)
  have h_S_mat : (sMap f q).toMatrix bProdFin b_sum =
      sylvester f q f.natDegree q.natDegree := sMap_toMatrix f q
  have h_psi_mat : (psiMap f q.natDegree).toMatrix bProdFin b_sum =
      sylvester f 1 f.natDegree q.natDegree := by
    have := toMatrix_sylvesterMap' f 1 (m := f.natDegree) (n := q.natDegree) le_rfl (by simp)
    exact this
  have h_comp : sMap f q = (psiMap f q.natDegree).comp (bMap f hf q) := by
    apply LinearMap.ext
    intro p
    calc sMap f q p
        = (psiEquiv f hf q.natDegree) ((psiEquiv f hf q.natDegree).symm (sMap f q p)) := by
            rw [LinearEquiv.apply_symm_apply]
      _ = psiMap f q.natDegree ((psiEquiv f hf q.natDegree).symm (sMap f q p)) := rfl
      _ = (psiMap f q.natDegree).comp (bMap f hf q) p := by
          dsimp [bMap]
  have h_mat_comp : (sMap f q).toMatrix bProdFin b_sum =
      (psiMap f q.natDegree).toMatrix bProdFin b_sum *
        (bMap f hf q).toMatrix bProdFin bProdFin := by
    rw [h_comp, LinearMap.toMatrix_comp _ bProdFin]
  have h_det_S : ((sMap f q).toMatrix bProdFin b_sum).det = resultant f q := by
    rw [h_S_mat, resultant]
  have h_det_psi : ((psiMap f q.natDegree).toMatrix bProdFin b_sum).det = 1 :=
    psi_toMatrix_det_one f hf q.natDegree
  have h_det_B_fin : ((bMap f hf q).toMatrix bProdFin bProdFin).det =
      LinearMap.det (bMap f hf q) := by
    rw [← LinearMap.det_toMatrix bProdFin]
  have h_det_mul : LinearMap.det (bMap f hf q) = LinearMap.det (mulModLinear f hf q) :=
    det_B_eq_det_mulMod f hf q
  rw [h_mat_comp, Matrix.det_mul] at h_det_S
  rw [h_det_psi, one_mul] at h_det_S
  rw [h_det_B_fin, h_det_mul] at h_det_S
  exact h_det_S

end Polynomial
