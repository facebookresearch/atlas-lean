/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Generators

/-!
# Reducing cocycles on the representative point groups

This file collects the tools used to put the cocycle of an integral plane group with one of the
representative point groups of `MathlibExt.Geometry.Wallpaper.PointGroupClass` into normal form,
by conjugating with translations and with elements of `GL₂(ℤ)` normalizing the point group.

* `MathlibExt.Geometry.Wallpaper.IsIntegralGroup.exists_eq_cocycleGroup_of_pointGroup_eq`: an
  integral group with point group `Q` is the group of a cocycle on `Q`.
* `MathlibExt.Geometry.Wallpaper.IsCocycle.mem_intLattice_mul`: the matrices on which a cocycle
  takes values in `ℤ²` are closed under products, so it suffices to check generators.
* `MathlibExt.Geometry.Wallpaper.affConj_of_generators`: if a translation makes a cocycle agree
  with another one modulo `ℤ²` on generators `R` and `M` of the point group, the two groups are
  affinely conjugate.
* `MathlibExt.Geometry.Wallpaper.affConj_affOfInt`: conjugating by an element `M` of `GL₂(ℤ)`
  that normalizes the point group replaces the cocycle `t` by `A ↦ M (t (M⁻¹ A M))`.
* `MathlibExt.Geometry.Wallpaper.IsCocycle.sub_mem_intLattice_of_mul_eq`: for a reflection `M`
  and a rotation `R` with `R M = M R'`, a cocycle that is integral on `R` and `R'` satisfies
  `R (t M) - t M ∈ ℤ²`.
* `MathlibExt.Geometry.Wallpaper.GL2.exists_sub_r2` and its analogues: for each rotation `R` among
  the generators, a translation `s` with `v + s - R s = 0`.
-/

@[expose] public section

noncomputable section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

variable {P : Subgroup (GL (Fin 2) ℤ)} {t t' u : GL (Fin 2) ℤ → E 2}

/-! ### Cocycles that are integral on generators -/

/-- The matrices on which a cocycle is integral are closed under products. -/
theorem IsCocycle.mem_intLattice_mul (hu : IsCocycle P u) {A B : GL (Fin 2) ℤ} (hA : A ∈ P)
    (hB : B ∈ P) (huA : u A ∈ intLattice) (huB : u B ∈ intLattice) :
    u (A * B) ∈ intLattice := by
  rw [← sub_sub_cancel (u A + intLinear A (u B)) (u (A * B))]
  exact sub_mem (add_mem huA (intLinear_mem_intLattice A huB)) (hu A hA B hB)

/-- A cocycle integral on `R` is integral on every power of `R`. -/
theorem IsCocycle.mem_intLattice_pow (hu : IsCocycle P u) {R : GL (Fin 2) ℤ} (hR : R ∈ P)
    (huR : u R ∈ intLattice) : ∀ k : ℕ, u (R ^ k) ∈ intLattice
  | 0 => by
    rw [pow_zero]
    exact hu.apply_one_mem
  | k + 1 => by
    rw [pow_succ']
    exact hu.mem_intLattice_mul hR (P.pow_mem hR k) huR (hu.mem_intLattice_pow hR huR k)

/-- The difference of two cocycles is a cocycle. -/
theorem IsCocycle.sub (ht : IsCocycle P t) (ht' : IsCocycle P t') :
    IsCocycle P fun A ↦ t A - t' A := by
  intro A hA B hB
  convert sub_mem (ht A hA B hB) (ht' A hA B hB) using 1
  simp only [map_sub]
  abel

/-- If `R M = M R'` and a cocycle is integral on `R` and `R'`, then `R (t M) - t M ∈ ℤ²`. -/
theorem IsCocycle.sub_mem_intLattice_of_mul_eq (hu : IsCocycle P u) {R M R' : GL (Fin 2) ℤ}
    (hR : R ∈ P) (hM : M ∈ P) (hR' : R' ∈ P) (hrel : R * M = M * R')
    (huR : u R ∈ intLattice) (huR' : u R' ∈ intLattice) :
    intLinear R (u M) - u M ∈ intLattice := by
  have h1 := hu R hR M hM
  have h2 := hu M hM R' hR'
  rw [hrel] at h1
  have e : intLinear R (u M) - u M = (u R + intLinear R (u M) - u (M * R')) -
      (u M + intLinear M (u R') - u (M * R')) - u R + intLinear M (u R') := by
    abel
  rw [e]
  exact add_mem (sub_mem (sub_mem h1 h2) huR) (intLinear_mem_intLattice M huR')

/-- If `M * M = 1`, a cocycle satisfies `t M + M (t M) ∈ ℤ²`. -/
theorem IsCocycle.add_mem_intLattice_of_mul_self (hu : IsCocycle P u) {M : GL (Fin 2) ℤ}
    (hM : M ∈ P) (hMM : M * M = 1) : u M + intLinear M (u M) ∈ intLattice := by
  have h := hu M hM M hM
  rw [hMM] at h
  rw [← sub_add_cancel (u M + intLinear M (u M)) (u 1)]
  exact add_mem h hu.apply_one_mem

/-! ### Conjugating by a translation -/

/-- Conjugating by the translation by `s` replaces the cocycle `t` by `A ↦ t A + s - A s`. -/
theorem affConj_translate (ht : IsCocycle P t) (s : E 2) :
    AffConj (cocycleGroup P t ht)
      (cocycleGroup P (fun A ↦ t A + s - intLinear A s) (ht.translate s)) :=
  ⟨_, conjBy_constVAdd_cocycleGroup ht s⟩

/-- Let `P` consist of the products `R ^ k` and `R ^ k * M`. If the translation by `s` makes `t`
agree with `t'` modulo `ℤ²` on `R` and on `M`, the groups of `t` and `t'` are affinely
conjugate. -/
theorem affConj_of_generators (ht : IsCocycle P t) (ht' : IsCocycle P t')
    {R M : GL (Fin 2) ℤ} (hR : R ∈ P) (hM : M ∈ P)
    (hgen : ∀ A ∈ P, ∃ k : ℕ, A = R ^ k ∨ A = R ^ k * M) (s : E 2)
    (hsR : t R + s - intLinear R s - t' R ∈ intLattice)
    (hsM : t M + s - intLinear M s - t' M ∈ intLattice) :
    AffConj (cocycleGroup P t ht) (cocycleGroup P t' ht') := by
  refine ⟨AffineEquiv.constVAdd ℝ (E 2) s, ?_⟩
  rw [conjBy_constVAdd_cocycleGroup]
  refine cocycleGroup_congr _ _ fun A hA ↦ ?_
  have hd : IsCocycle P fun A ↦ t A + s - intLinear A s - t' A := (ht.translate s).sub ht'
  obtain ⟨k, rfl | rfl⟩ := hgen A hA
  · exact hd.mem_intLattice_pow hR hsR k
  · exact hd.mem_intLattice_mul (P.pow_mem hR k) hM (hd.mem_intLattice_pow hR hsR k) hsM

/-- Changing the point group along an equality, and the cocycle by integer vectors, does not
change the group. -/
private theorem cocycleGroup_congr_of_eq {P' : Subgroup (GL (Fin 2) ℤ)} (ht : IsCocycle P t)
    (ht' : IsCocycle P' t') (hP : P = P') (h : ∀ A ∈ P', t A - t' A ∈ intLattice) :
    cocycleGroup P t ht = cocycleGroup P' t' ht' := by
  subst hP
  exact cocycleGroup_congr ht ht' h

/-- If `M ∈ GL₂(ℤ)` normalizes `P`, conjugating by `M` replaces the cocycle `t` on `P` by
`A ↦ M (t (M⁻¹ A M))`. -/
theorem affConj_affOfInt (ht : IsCocycle P t) (M : GL (Fin 2) ℤ)
    (hM : P.map (MulAut.conj M).toMonoidHom = P) :
    AffConj (cocycleGroup P t ht)
      (cocycleGroup P (fun A ↦ intLinear M (t (M⁻¹ * A * M))) (hM ▸ ht.conj M)) :=
  ⟨affOfInt M 0, (conjBy_affOfInt_cocycleGroup ht M).trans
    (cocycleGroup_congr_of_eq _ _ hM fun A _ ↦ by rw [sub_self]; exact zero_mem _)⟩

/-- The integral model of a split wallpaper group is the group of the zero cocycle. -/
theorem WallpaperType.intModel_eq_of_glide_eq {w : WallpaperType} (hw : w.glide = (0, 0)) :
    w.intModel = cocycleGroup w.pointGroupClass.subgroup 0 isCocycle_zero := by
  refine cocycleGroup_congr _ _ fun A _ ↦ ?_
  have h : halfVec 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [halfVec]
  simp only [WallpaperType.cocycle, hw, h, glideCocycle, ite_self, Pi.zero_apply, sub_zero]
  exact zero_mem _

/-- An integral group with point group `Q` is the group of a cocycle on `Q`. -/
theorem IsIntegralGroup.exists_eq_cocycleGroup_of_pointGroup_eq {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) {Q : Subgroup (GL (Fin 2) ℤ)} (hP : pointGroup Γ = Q) :
    ∃ t : GL (Fin 2) ℤ → E 2, ∃ ht : IsCocycle Q t, Γ = cocycleGroup Q t ht := by
  obtain ⟨t, ht, hΓt⟩ := hΓ.exists_eq_cocycleGroup
  revert ht hΓt
  rw [hP]
  exact fun ht hΓt ↦ ⟨t, ht, hΓt⟩

/-- If a translation makes `t R` vanish and the group of every cocycle integral on `R` is
affinely conjugate to `Γ'`, so is the group of `t`. -/
theorem affConj_of_rotation (ht : IsCocycle P t) {R : GL (Fin 2) ℤ}
    (hfix : ∀ v : E 2, ∃ s : E 2, v + s - intLinear R s = 0) {Γ' : Subgroup (AffineGroup 2)}
    (h : ∀ u (hu : IsCocycle P u), u R ∈ intLattice → AffConj (cocycleGroup P u hu) Γ') :
    AffConj (cocycleGroup P t ht) Γ' := by
  obtain ⟨s, hs⟩ := hfix (t R)
  refine (affConj_translate ht s).trans (h _ _ ?_)
  rw [hs]
  exact zero_mem _

/-! ### Translations fixing a rotation part -/

namespace GL2

/-- A translation `s` with `v + s - `-1` s = 0`. -/
theorem exists_sub_r2 (v : E 2) : ∃ s : E 2, v + s - intLinear r2 s = 0 :=
  ⟨WithLp.toLp 2 ![-v 0 / 2, -v 1 / 2], by ext i; fin_cases i <;> simp [Fin.sum_univ_two] <;> ring⟩

/-- A translation `s` with `v + s - `r3` s = 0`. -/
theorem exists_sub_r3 (v : E 2) : ∃ s : E 2, v + s - intLinear r3 s = 0 :=
  ⟨WithLp.toLp 2 ![-(2 * v 0 - v 1) / 3, -(v 0 + v 1) / 3], by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two] <;> ring⟩

/-- A translation `s` with `v + s - `r4` s = 0`. -/
theorem exists_sub_r4 (v : E 2) : ∃ s : E 2, v + s - intLinear r4 s = 0 :=
  ⟨WithLp.toLp 2 ![-(v 0 - v 1) / 2, -(v 0 + v 1) / 2], by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two] <;> ring⟩

/-- A translation `s` with `v + s - `r6` s = 0`. -/
theorem exists_sub_r6 (v : E 2) : ∃ s : E 2, v + s - intLinear r6 s = 0 :=
  ⟨WithLp.toLp 2 ![v 1 - v 0, -v 0], by ext i; fin_cases i <;> simp [Fin.sum_univ_two]⟩

end GL2

/-- If every matrix of a class is a power `R ^ k` with `k < n`, every element of its subgroup is a
power of `R`. -/
theorem exists_eq_pow_of_forall_mem_elements {c : PointGroupClass} {R : GL (Fin 2) ℤ} (n : ℕ)
    (h : ∀ a ∈ c.elements, ∃ k < n, a = (R : Matrix (Fin 2) (Fin 2) ℤ) ^ k) :
    ∀ A ∈ c.subgroup, ∃ k : ℕ, A = R ^ k := by
  intro A hA
  obtain ⟨k, -, hk⟩ := h _ (PointGroupClass.mem_subgroup.1 hA)
  exact ⟨k, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hk)⟩

/-- If every matrix of a class is `R ^ k` or `R ^ k * M` with `k < n`, every element of its
subgroup has this form. -/
theorem exists_eq_pow_or_of_forall_mem_elements {c : PointGroupClass} {R M : GL (Fin 2) ℤ}
    (n : ℕ) (h : ∀ a ∈ c.elements, ∃ k < n, a = (R : Matrix (Fin 2) (Fin 2) ℤ) ^ k ∨
      a = (R : Matrix (Fin 2) (Fin 2) ℤ) ^ k * (M : Matrix (Fin 2) (Fin 2) ℤ)) :
    ∀ A ∈ c.subgroup, ∃ k : ℕ, A = R ^ k ∨ A = R ^ k * M := by
  intro A hA
  obtain ⟨k, -, hk⟩ := h _ (PointGroupClass.mem_subgroup.1 hA)
  refine ⟨k, hk.imp (fun hk ↦ Units.ext ?_) (fun hk ↦ Units.ext ?_)⟩
  · rw [Units.val_pow_eq_pow_val]
    exact hk
  · rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact hk

/-- If `R` generates `P` and a translation makes `t R` vanish, the group of `t` is affinely
conjugate to the split group of `P`. -/
theorem affConj_zero_of_cyclic (ht : IsCocycle P t) {R : GL (Fin 2) ℤ} (hR : R ∈ P)
    (hgen : ∀ A ∈ P, ∃ k : ℕ, A = R ^ k)
    (hfix : ∀ v : E 2, ∃ s : E 2, v + s - intLinear R s = 0) :
    AffConj (cocycleGroup P t ht) (cocycleGroup P 0 isCocycle_zero) := by
  obtain ⟨s, hs⟩ := hfix (t R)
  have hsR : t R + s - intLinear R s - (0 : GL (Fin 2) ℤ → E 2) R ∈ intLattice := by
    rw [Pi.zero_apply, sub_zero, hs]
    exact zero_mem _
  exact affConj_of_generators ht isCocycle_zero hR hR
    (fun A hA ↦ (hgen A hA).imp fun _ h ↦ Or.inl h) s hsR hsR

end MathlibExt.Geometry.Wallpaper
