/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeCosetsGamma1

/-!
# The Hecke operator `T_p` on cusp forms on `Γ₁(N)` as a sum over cosets

For a prime `p` not dividing `N`, let `Δ_p` (`CongruenceSubgroup.heckeSetGamma1 N p`) be the set of
integral matrices of determinant `p` congruent to `(1 *; 0 p)` modulo `N`.

* `CongruenceSubgroup.mem_doubleCoset_diag_Gamma1_iff`: `Δ_p` is the double coset
  `Γ₁(N) (1 0; 0 p) Γ₁(N)` of integral matrices;
* `CuspForm.doubleCoset_diag_Gamma1_eq_iUnion`, `CuspForm.heckeCosetRepsGamma1_disjoint`: in
  `GL₂(ℝ)` it is the disjoint union of the right cosets `Γ₁(N) a` over the `p + 1` matrices `a` of
  `CuspForm.heckeCosetRepsGamma1 p σ`;
* `CuspForm.heckeTq_Gamma1_apply_of_eq`: the operator `T_p` of `CuspForm.heckeTq` for `Γ₁(N)` is
  the double coset operator of `(1 0; 0 p)`;
* `CuspForm.coe_heckeT_Gamma1_eq_sum`: the operator `T_p` of `CuspForm.heckeT` for `Γ₁(N)` sends
  `f` to `∑_δ f ∣[k] δ` over any set of representatives `δ` of the right cosets of `Γ₁(N)` in
  `Δ_p`, in particular over `CuspForm.heckeCosetRepsGamma1 p σ`.

The slash action is Mathlib's, with the factor `det(α)^(k-1)`.

## References

* W. A. Stein, *Explicitly Computing Modular Forms*, §8.3.1, pp. 126–128.
-/

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups ModularForm Pointwise

namespace CongruenceSubgroup

variable {N p : ℕ}

-- `(1 0; 0 p) ∈ Δ_p`.
theorem diag_mem_heckeSetGamma1 : !![1, 0; 0, (p : ℤ)] ∈ heckeSetGamma1 N p :=
  mem_heckeSetGamma1.2 ⟨by rw [Matrix.det_fin_two_of]; ring, by simp, by simp, by simp⟩

-- Membership in the double coset `Γ₁(N) β Γ₁(N)` of integral matrices is preserved by left
-- multiplication by `Γ₁(N)`.
theorem mul_mem_doubleCoset_Gamma1 {β y : Matrix (Fin 2) (Fin 2) ℤ} {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) (hy : y ∈ intSet (Gamma1 N) * {β} * intSet (Gamma1 N)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * y ∈ intSet (Gamma1 N) * {β} * intSet (Gamma1 N) := by
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := (mem_intSet_mul_iff _ β y).1 hy
  refine (mem_intSet_mul_iff _ β _).2 ⟨γ * g₁, (Gamma1 N).mul_mem hγ hg₁, g₂, hg₂, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

-- The representatives `heckeRepsGamma1 p σ` lie in the double coset `Γ₁(N) (1 0; 0 p) Γ₁(N)`,
-- for a prime `p` not dividing `N` and `σ ∈ Γ₀(N)` with lower right entry congruent to `p`:
-- `(1 j; 0 p) = (1 0; 0 p) (1 j; 0 1)`, and `σ (p 0; 0 1) = (σ γ₁) (1 0; 0 p) γ₂` with
-- `γ₁ = (p -v; N u)` and `γ₂ = (u p v; -N 1)` for `u p + v N = 1`.
theorem mem_doubleCoset_diag_Gamma1_of_mem_heckeRepsGamma1 (hp : p.Prime) (hpN : ¬ p ∣ N)
    {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 N) (hσp : ((σ 1 1 : ℤ) : ZMod N) = p)
    {r : Matrix (Fin 2) (Fin 2) ℤ} (hr : r ∈ heckeRepsGamma1 p σ) :
    r ∈ intSet (Gamma1 N) * {!![1, 0; 0, (p : ℤ)]} * intSet (Gamma1 N) := by
  rw [heckeRepsGamma1, Finset.mem_insert, Finset.mem_image] at hr
  rcases hr with rfl | ⟨j, -, rfl⟩
  · have hcop : IsCoprime (p : ℤ) N :=
      Int.isCoprime_iff_gcd_eq_one.2 (by
        rw [Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
    obtain ⟨u, v, huv⟩ := hcop
    let γ₁ : SL(2, ℤ) := ⟨!![(p : ℤ), -v; (N : ℤ), u], by
      rw [Matrix.det_fin_two_of]; linear_combination huv⟩
    let γ₂ : SL(2, ℤ) := ⟨!![u * p, v; -(N : ℤ), 1], by
      rw [Matrix.det_fin_two_of]; linear_combination huv⟩
    have huvN : (u : ZMod N) * p = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod N) huv
      push_cast at this
      rw [ZMod.natCast_self, mul_zero, add_zero] at this
      exact this
    have hσ0 : (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.1 hσ
    have hda := gamma0_d_mul_a N ⟨σ, hσ⟩
    change (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) *
      (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) = 1 at hda
    rw [hσp] at hda
    have e₁ : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) = !![(p : ℤ), -v; (N : ℤ), u] := rfl
    have e₂ : (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) = !![u * p, v; -(N : ℤ), 1] := rfl
    have h₁ : σ * γ₁ ∈ Gamma1 N := by
      rw [Gamma1_mem, Matrix.SpecialLinearGroup.coe_mul, e₁]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      simp only [ZMod.natCast_self, hσ0, hσp]
      exact ⟨by linear_combination hda, by linear_combination huvN, by ring⟩
    have h₂ : γ₂ ∈ Gamma1 N := by
      rw [Gamma1_mem, e₂]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      simp only [ZMod.natCast_self, neg_zero]
      exact ⟨huvN, trivial, trivial⟩
    refine (mem_intSet_mul_iff _ _ _).2 ⟨σ * γ₁, h₁, γ₂, h₂, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [e₁, e₂]
    symm
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
      first | ring1 | linear_combination (p : ℤ) * huv | linear_combination huv
  · let T : SL(2, ℤ) := ⟨!![1, (j : ℤ); 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    have hT : T ∈ Gamma1 N := by
      rw [Gamma1_mem]; simp [T]
    refine (mem_intSet_mul_iff _ _ _).2 ⟨1, (Gamma1 N).one_mem, T, hT, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    simp only [T]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/- There is `σ ∈ Γ₀(N)` with lower right entry congruent to `p`, for `p` prime to `N`, by main's
`gamma0Units_surjective`. -/
private theorem exists_mem_Gamma0_lowerRight_eq [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ σ : SL(2, ℤ), σ ∈ Gamma0 N ∧ ((σ 1 1 : ℤ) : ZMod N) = p := by
  obtain ⟨σ, hσ⟩ := gamma0Units_surjective N
    (ZMod.unitOfCoprime p ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN))
  refine ⟨σ, σ.2, ?_⟩
  have h := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) hσ
  have h2 : Gamma0Map N σ = p := by simpa [val_gamma0Units] using h
  exact h2

/-- **`Δ_p` is one double coset.** For a prime `p` not dividing `N`, an integral matrix lies in the
double coset `Γ₁(N) (1 0; 0 p) Γ₁(N)` if and only if it lies in `Δ_p`, the set of integral
matrices of determinant `p` congruent to `(1 *; 0 p)` modulo `N`. -/
theorem mem_doubleCoset_diag_Gamma1_iff [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (y : Matrix (Fin 2) (Fin 2) ℤ) :
    y ∈ intSet (Gamma1 N) * {!![1, 0; 0, (p : ℤ)]} * intSet (Gamma1 N) ↔
      y ∈ heckeSetGamma1 N p := by
  constructor
  · intro hy
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := (mem_intSet_mul_iff _ _ y).1 hy
    exact mem_heckeSetGamma1_mul hg₂ (mul_mem_heckeSetGamma1 hg₁ diag_mem_heckeSetGamma1)
  · intro hy
    obtain ⟨σ, hσ, hσp⟩ := exists_mem_Gamma0_lowerRight_eq hp hpN
    obtain ⟨γ, hγ, r, hr, rfl⟩ := exists_mem_Gamma1_mul_eq hp hpN hσ hσp hy
    exact mul_mem_doubleCoset_Gamma1 hγ
      (mem_doubleCoset_diag_Gamma1_of_mem_heckeRepsGamma1 hp hpN hσ hσp hr)

end CongruenceSubgroup

namespace CuspForm

open CongruenceSubgroup ModularForm

variable {N p : ℕ} {k : ℤ}

/-- The representatives `heckeRepsGamma1 p σ` in `GL₂(ℝ)`: main's `heckeUpperMatrix p j`,
`0 ≤ j < p`, which is `(1 j; 0 p)` for `p ≠ 0`, and `σ` times main's `heckeDiagMatrix p`, which is
`σ (p 0; 0 1)`. -/
noncomputable def heckeCosetRepsGamma1 (p : ℕ) (σ : SL(2, ℤ)) : Finset (GL (Fin 2) ℝ) :=
  insert (Matrix.SpecialLinearGroup.mapGL ℝ σ * heckeDiagMatrix p)
    ((Finset.range p).image (heckeUpperMatrix p))

/- The matrix of `mapGL ℝ γ`, as the cast of the integral matrix. -/
private theorem coe_mapGL_eq_map (γ : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) := by
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rfl

/- The matrix `(p 0; 0 1)` over `ℝ`, as the cast of the integral matrix. -/
private theorem diag_eq_map (p : ℕ) :
    (!![(p : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![(p : ℤ), 0; 0, 1]).map (Int.cast : ℤ → ℝ) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp

/- Each element of `heckeCosetRepsGamma1 p σ` is the image of the matching element of
`heckeRepsGamma1 p σ`, and conversely. -/
private theorem exists_eq_map_iff_heckeCosetRepsGamma1 (hp : p.Prime) (σ : SL(2, ℤ))
    (a : GL (Fin 2) ℝ) (r : Matrix (Fin 2) (Fin 2) ℤ)
    (h : (a : Matrix (Fin 2) (Fin 2) ℝ) = r.map (Int.cast : ℤ → ℝ)) :
    a ∈ heckeCosetRepsGamma1 p σ ↔ r ∈ heckeRepsGamma1 p σ := by
  have hp0 := hp.ne_zero
  have hdiag : ((Matrix.SpecialLinearGroup.mapGL ℝ σ * heckeDiagMatrix p : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) =
      ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1]).map (Int.cast : ℤ → ℝ) := by
    rw [Units.val_mul, coe_mapGL_eq_map, val_heckeDiagMatrix hp0, diag_eq_map]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  have hup : ∀ j : ℕ, ((heckeUpperMatrix p j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1, (j : ℤ); 0, (p : ℤ)]).map (Int.cast : ℤ → ℝ) := by
    intro j
    rw [val_heckeUpperMatrix hp0]
    ext i l
    fin_cases i <;> fin_cases l <;> simp
  have hinj : Function.Injective (Matrix.map · (Int.cast : ℤ → ℝ) :
      Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.map_injective Int.cast_injective
  rw [heckeCosetRepsGamma1, CongruenceSubgroup.heckeRepsGamma1, Finset.mem_insert,
    Finset.mem_image, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inl (hinj (h.symm.trans hdiag))
    · exact Or.inr ⟨j, hj, hinj ((hup j).symm.trans h)⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inl (Units.ext (h.trans hdiag.symm))
    · exact Or.inr ⟨j, hj, Units.ext ((hup j).trans h.symm)⟩

/- Every element of `heckeCosetRepsGamma1 p σ` is the image of an integral matrix. -/
private theorem exists_map_of_mem_heckeCosetRepsGamma1 (hp : p.Prime) {σ : SL(2, ℤ)}
    {a : GL (Fin 2) ℝ} (ha : a ∈ heckeCosetRepsGamma1 p σ) :
    ∃ r : Matrix (Fin 2) (Fin 2) ℤ, (a : Matrix (Fin 2) (Fin 2) ℝ) = r.map (Int.cast : ℤ → ℝ) := by
  rw [heckeCosetRepsGamma1, Finset.mem_insert, Finset.mem_image] at ha
  rcases ha with rfl | ⟨j, -, rfl⟩
  · refine ⟨(σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(p : ℤ), 0; 0, 1], ?_⟩
    rw [Units.val_mul, coe_mapGL_eq_map, val_heckeDiagMatrix hp.ne_zero, diag_eq_map]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  · refine ⟨!![1, (j : ℤ); 0, (p : ℤ)], ?_⟩
    rw [val_heckeUpperMatrix hp.ne_zero]
    ext i l
    fin_cases i <;> fin_cases l <;> simp

-- The image of `Δ_p` in `GL₂(ℝ)` is the double coset `Γ₁(N) (1 0; 0 p) Γ₁(N)`.
theorem doubleCoset_diag_Gamma1_eq [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) :
    (((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup _) : Set (GL (Fin 2) ℝ)) *
        {Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL _ (det_diag_ne_zero hp))} *
        (((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup _) :
          Set (GL (Fin 2) ℝ)) =
      {x : GL (Fin 2) ℝ | ∃ y ∈ heckeSetGamma1 N p,
        (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ)} := by
  ext x
  rw [mem_mul_singleton_mul_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hx⟩
    exact ⟨y, (mem_doubleCoset_diag_Gamma1_iff hp hpN y).1 hy, hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨y, (mem_doubleCoset_diag_Gamma1_iff hp hpN y).2 hy, hx⟩

/-- **The decomposition of `Γ₁(N) (1 0; 0 p) Γ₁(N)` into right cosets.** For a prime `p` not
dividing `N` and `σ ∈ Γ₀(N)` with lower right entry congruent to `p`, in `GL₂(ℝ)` the double coset
`Γ₁(N) (1 0; 0 p) Γ₁(N)`, the image of `Δ_p`, is the union of the right cosets `Γ₁(N) a` over
`heckeCosetRepsGamma1 p σ`, a disjoint union (`heckeCosetRepsGamma1_disjoint`). -/
theorem doubleCoset_diag_Gamma1_eq_iUnion [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma0 N) (hσp : ((σ 1 1 : ℤ) : ZMod N) = p) :
    {x : GL (Fin 2) ℝ | ∃ y ∈ heckeSetGamma1 N p,
        (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ)} =
      ⋃ a ∈ heckeCosetRepsGamma1 p σ,
        (((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup _) :
          Set (GL (Fin 2) ℝ)) * {a} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, Set.mul_singleton, Set.mem_image,
    SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨γ, hγ, r, hr, rfl⟩ := exists_mem_Gamma1_mul_eq hp hpN hσ hσp hy
    obtain ⟨a, ha⟩ : ∃ a : GL (Fin 2) ℝ, (a : Matrix (Fin 2) (Fin 2) ℝ) =
        r.map (Int.cast : ℤ → ℝ) := by
      rw [CongruenceSubgroup.heckeRepsGamma1, Finset.mem_insert, Finset.mem_image] at hr
      rcases hr with rfl | ⟨j, -, rfl⟩
      · refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ σ * heckeDiagMatrix p, ?_⟩
        rw [Units.val_mul, coe_mapGL_eq_map, val_heckeDiagMatrix hp.ne_zero, diag_eq_map]
        exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
      · refine ⟨heckeUpperMatrix p j, ?_⟩
        rw [val_heckeUpperMatrix hp.ne_zero]
        ext i l
        fin_cases i <;> fin_cases l <;> simp
    refine ⟨a, (exists_eq_map_iff_heckeCosetRepsGamma1 hp σ a r ha).2 hr,
      Matrix.SpecialLinearGroup.mapGL ℝ γ, Subgroup.mem_map.2 ⟨γ, hγ, rfl⟩, ?_⟩
    apply Units.ext
    rw [Units.val_mul, coe_mapGL_eq_map, ha, hx]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  · rintro ⟨a, ha, _, hg, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
    obtain ⟨r, hr⟩ := exists_map_of_mem_heckeCosetRepsGamma1 hp ha
    have hrR := (exists_eq_map_iff_heckeCosetRepsGamma1 hp σ a r hr).1 ha
    refine ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) * r,
      mul_mem_heckeSetGamma1 hγ (heckeRepsGamma1_subset hσ hσp hrR), ?_⟩
    rw [Units.val_mul, coe_mapGL_eq_map, hr]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm

/-- For a prime `p`, the right cosets `Γ₁(N) a` indexed by distinct elements `a` of
`heckeCosetRepsGamma1 p σ` are disjoint: two of them that meet have the same representative. -/
theorem heckeCosetRepsGamma1_disjoint (hp : p.Prime) {σ : SL(2, ℤ)} {a a' : GL (Fin 2) ℝ}
    (ha : a ∈ heckeCosetRepsGamma1 p σ) (ha' : a' ∈ heckeCosetRepsGamma1 p σ)
    (h : (((((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup _) :
      Set (GL (Fin 2) ℝ)) * {a}) ∩ ((((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) :
        Subgroup _) : Set (GL (Fin 2) ℝ)) * {a'})).Nonempty) :
    a = a' := by
  obtain ⟨r, hr⟩ := exists_map_of_mem_heckeCosetRepsGamma1 hp ha
  obtain ⟨r', hr'⟩ := exists_map_of_mem_heckeCosetRepsGamma1 hp ha'
  have hrR := (exists_eq_map_iff_heckeCosetRepsGamma1 hp σ a r hr).1 ha
  have hrR' := (exists_eq_map_iff_heckeCosetRepsGamma1 hp σ a' r' hr').1 ha'
  obtain ⟨z, hz₁, hz₂⟩ := h
  rw [Set.mul_singleton, Set.mem_image] at hz₁ hz₂
  obtain ⟨_, hg, hz⟩ := hz₁
  obtain ⟨_, hg', hz'⟩ := hz₂
  obtain ⟨γ, -, rfl⟩ := Subgroup.mem_map.1 hg
  obtain ⟨γ', -, rfl⟩ := Subgroup.mem_map.1 hg'
  have hmat : (γ : Matrix (Fin 2) (Fin 2) ℤ) * r = γ' * r' := by
    apply Matrix.map_injective (f := (Int.cast : ℤ → ℝ)) Int.cast_injective
    have k1 : ((γ : Matrix (Fin 2) (Fin 2) ℤ) * r).map (Int.cast : ℤ → ℝ) =
        (z : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← hz, Units.val_mul, coe_mapGL_eq_map, hr]
      exact Matrix.map_mul (f := Int.castRingHom ℝ)
    have k2 : ((γ' : Matrix (Fin 2) (Fin 2) ℤ) * r').map (Int.cast : ℤ → ℝ) =
        (z : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← hz', Units.val_mul, coe_mapGL_eq_map, hr']
      exact Matrix.map_mul (f := Int.castRingHom ℝ)
    exact k1.trans k2.symm
  have hrr := heckeRepsGamma1_eq_of_mul_eq hp hrR hrR' hmat
  subst hrr
  exact Units.ext (hr.trans hr'.symm)

/-- **Shimura's `T_p` for `Γ₁(N)` is one double coset operator.** For a prime `p` not dividing
`N`, the operator `T_p` of `CuspForm.heckeTq` for `Γ = Γ₁(N)` is the double coset operator of
`(1 0; 0 p)`: the integral `β` with `det β = p` and `β ≡ (1 0; 0 p) (mod N)` lie in `Δ_p`, which is
the double coset `Γ₁(N) (1 0; 0 p) Γ₁(N)` (`mem_doubleCoset_diag_Gamma1_iff`). -/
theorem heckeTq_Gamma1_apply_of_eq [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) (q : ℕ)
    (hq : q ≠ 0) (h : q = p) (f : CuspForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    heckeTq N le_rfl q hq f =
      doubleCosetMap ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
        (intMatrixToGL _ (det_diag_ne_zero hp)) f := by
  subst h
  have hD : (!![1, 0; 0, (q : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det = q := by
    simp [Matrix.det_fin_two_of]
  have hDN : (!![1, 0; 0, (q : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) =
      !![1, 0; 0, (q : ZMod N)] := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp
  rw [heckeTq_apply_eq_sum N le_rfl q hq {!![1, 0; 0, (q : ℤ)]}
    (fun b hb => (Finset.mem_singleton.1 hb) ▸ ⟨hD, hDN⟩) ?_ ?_ f]
  · rw [Finset.sum_eq_single_of_mem ⟨_, Finset.mem_singleton_self _⟩ (Finset.mem_attach _ _)]
    intro b _ hb
    exact absurd (Subtype.ext (Finset.mem_singleton.1 b.2)) hb
  · intro β hβ hβN
    refine ⟨_, Finset.mem_singleton_self _, (doubleCoset_eq_of_mem _ ?_).symm⟩
    refine (mem_doubleCoset_diag_Gamma1_iff hp hpN β).2 (mem_heckeSetGamma1.2 ⟨hβ, ?_, ?_, ?_⟩) <;>
      [have := congrFun (congrFun hβN 0) 0; have := congrFun (congrFun hβN 1) 0;
        have := congrFun (congrFun hβN 1) 1] <;>
      simpa only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one] using this
  · intro b hb b' hb' _
    rw [Finset.mem_singleton.1 hb, Finset.mem_singleton.1 hb']

/-- **The Hecke operator `T_p` on cusp forms on `Γ₁(N)` as a sum over cosets.** Let `p` be a prime
not dividing `N` and `f` a cusp form of weight `k` on `Γ₁(N)`. For every finite set `t` of
representatives of the right cosets of `Γ₁(N)` in `Δ_p`, the set of integral matrices of
determinant `p` congruent to `(1 *; 0 p)` modulo `N`, viewed in `GL₂(ℝ)`, the operator `T_p` of
`CuspForm.heckeT` for `Γ₁(N)` is `f ∣ T_p = ∑_{δ ∈ t} f ∣[k] δ`. In particular, for `σ ∈ Γ₀(N)`
with lower right entry congruent to `p`,
`f ∣ T_p = ∑_{j < p} f ∣[k] (1 j; 0 p) + f ∣[k] σ (p 0; 0 1)`. So the sum does not depend on the
representatives, and is a cusp form on `Γ₁(N)`, linear in `f`. -/
theorem coe_heckeT_Gamma1_eq_sum [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : CuspForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k) :
    (∀ t : Finset (GL (Fin 2) ℝ),
      {x : GL (Fin 2) ℝ | ∃ y ∈ heckeSetGamma1 N p,
          (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ)} =
        ⋃ a ∈ t, (((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup _) :
          Set (GL (Fin 2) ℝ)) * {a} →
      (∀ a ∈ t, ∀ a' ∈ t, (((((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) :
        Subgroup _) : Set (GL (Fin 2) ℝ)) * {a}) ∩
          ((((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup _) :
            Set (GL (Fin 2) ℝ)) * {a'})).Nonempty → a = a') →
      ⇑(heckeT N le_rfl p hp.ne_zero f) = ∑ a ∈ t, ⇑f ∣[k] a) ∧
    ∀ σ : SL(2, ℤ), σ ∈ Gamma0 N → ((σ 1 1 : ℤ) : ZMod N) = p →
      ⇑(heckeT N le_rfl p hp.ne_zero f) = ∑ a ∈ heckeCosetRepsGamma1 p σ, ⇑f ∣[k] a := by
  have key : ∀ t : Finset (GL (Fin 2) ℝ),
      {x : GL (Fin 2) ℝ | ∃ y ∈ heckeSetGamma1 N p,
          (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ)} =
        ⋃ a ∈ t, (((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup _) :
          Set (GL (Fin 2) ℝ)) * {a} →
      (∀ a ∈ t, ∀ a' ∈ t, (((((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) :
        Subgroup _) : Set (GL (Fin 2) ℝ)) * {a}) ∩
          ((((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ) : Subgroup _) :
            Set (GL (Fin 2) ℝ)) * {a'})).Nonempty → a = a') →
      ⇑(heckeT N le_rfl p hp.ne_zero f) = ∑ a ∈ t, ⇑f ∣[k] a := by
    intro t ht hdisj
    rw [heckeT_apply, heckeTm_apply_of_eq_one N _ _ _ (levelPart_prime hp hpN),
      heckeTq_Gamma1_apply_of_eq hp hpN _ _ (primeToPart_prime hp hpN),
      coe_doubleCosetMap_eq_sum _ _ f ((doubleCoset_diag_Gamma1_eq hp hpN).trans ht) hdisj]
  exact ⟨key, fun σ hσ hσp => key _ (doubleCoset_diag_Gamma1_eq_iUnion hp hpN hσ hσp)
    (fun a ha a' ha' h => heckeCosetRepsGamma1_disjoint hp ha ha' h)⟩

end CuspForm
