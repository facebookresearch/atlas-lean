/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.IntegralCoefficientTransport

/-!
# The Hecke eigenvalues of an eigenform of type `(k, ε)` are algebraic integers of one number field

Under the integral structure `ModularForm.HasIntegralStructureGamma1 N k`:

* `MetaMathlibExt.IntegralModelWeightOne.mem_span_nebentypusIntLattice`: every form of type
  `(k, ε)` is a `ℂ`-combination of forms of type `(k, ε)` with coefficients in `ℤ[ε]`;
* `MetaMathlibExt.IntegralModelWeightOne.exists_numberField_eigenvalues`: for a nonzero eigenform
  `f` of type `(k, ε)` of the Hecke operators `T_p`, `p ∤ N`, with eigenvalues `a(p)`, the `a(p)`
  are algebraic integers, and they lie, together with the values of `ε`, in one number field.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.IntegralModelWeightOne

open MetaMathlibExt.DeligneSerre67

variable {N : ℕ} [NeZero N]

-- Every element of `ℚ(ε)` has a positive integer multiple in `ℤ[ε]`.
theorem exists_nat_mul_mem_adjoin (ε : DirichletCharacter ℂ N) {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range ε)) :
    ∃ D : ℕ, 0 < D ∧ (D : ℂ) * x ∈ Algebra.adjoin ℤ (Set.range ε) := by
  have halg : ∀ y ∈ Set.range ε, IsAlgebraic ℚ y := by
    rintro _ ⟨d, rfl⟩; exact (isIntegral_dirichletCharacter ε d).tower_top.isAlgebraic
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, one_pos, by simpa using Algebra.subset_adjoin hy⟩
  | algebraMap q =>
    refine ⟨q.den, q.pos, ?_⟩
    have hq : (q.den : ℂ) * algebraMap ℚ ℂ q = (q.num : ℂ) := by
      rw [eq_ratCast (algebraMap ℚ ℂ) q, Rat.cast_def]; field_simp
    rw [hq]; exact intCast_mem _ _
  | add y z _ _ hy hz =>
    obtain ⟨D₁, h₁, hy⟩ := hy
    obtain ⟨D₂, h₂, hz⟩ := hz
    refine ⟨D₁ * D₂, Nat.mul_pos h₁ h₂, ?_⟩
    rw [show ((D₁ * D₂ : ℕ) : ℂ) * (y + z) = D₂ * (D₁ * y) + D₁ * (D₂ * z) by push_cast; ring]
    exact add_mem (mul_mem (natCast_mem _ _) hy) (mul_mem (natCast_mem _ _) hz)
  | mul y z _ _ hy hz =>
    obtain ⟨D₁, h₁, hy⟩ := hy
    obtain ⟨D₂, h₂, hz⟩ := hz
    refine ⟨D₁ * D₂, Nat.mul_pos h₁ h₂, ?_⟩
    rw [show ((D₁ * D₂ : ℕ) : ℂ) * (y * z) = (D₁ * y) * (D₂ * z) by push_cast; ring]
    exact mul_mem hy hz

-- A common positive denominator in `ℤ[ε]` for finitely many elements of `ℚ(ε)`.
theorem exists_nat_mul_mem_adjoin_fin (ε : DirichletCharacter ℂ N) {m : ℕ} (x : Fin m → ℂ)
    (hx : ∀ i, x i ∈ IntermediateField.adjoin ℚ (Set.range ε)) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, (D : ℂ) * x i ∈ Algebra.adjoin ℤ (Set.range ε) := by
  choose D hD hDx using fun i => exists_nat_mul_mem_adjoin ε (hx i)
  refine ⟨∏ i, D i, Finset.prod_pos fun i _ => hD i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i), Nat.cast_mul,
    mul_comm (D i : ℂ), mul_assoc]
  exact mul_mem (natCast_mem _ _) (hDx i)

-- Under the integral structure, every form of type `(k, ε)` is a `ℂ`-combination of forms of type
-- `(k, ε)` with coefficients in `ℤ[ε]`: transport its coefficients along `ℚ(ε)`-linear maps
-- `ℂ → ℚ(ε)` dual to a basis of the `ℚ(ε)`-span of the coefficients of an integral expansion.
theorem mem_span_nebentypusIntLattice {k : ℤ} (h : ModularForm.HasIntegralStructureGamma1 N k)
    {ε : DirichletCharacter ℂ N} {f : ModularForm (Gamma1 N) k}
    (hf : ModularForm.HasNebentypus ε f) :
    f ∈ Submodule.span ℂ (nebentypusIntLattice N k ε : Set (ModularForm (Gamma1 N) k)) := by
  set F := IntermediateField.adjoin ℚ (Set.range ε)
  have hεF : ∀ d, ε d ∈ F := fun d => IntermediateField.subset_adjoin ℚ _ ⟨d, rfl⟩
  obtain ⟨m, c, hc⟩ := exists_coeffTransport h f
  set C : Submodule F ℂ := Submodule.span F (Set.range c)
  have : FiniteDimensional F C := FiniteDimensional.span_of_finite F (Set.finite_range c)
  let b := Module.finBasis F C
  choose lam hlam using fun j => LinearMap.exists_extend (b.coord j)
  let Λ : Fin (Module.finrank F C) → ℂ →+ ℂ := fun j =>
    (F.val : F →+* ℂ).toAddMonoidHom.comp (lam j).toAddMonoidHom
  have hΛ : ∀ j x, Λ j x = (lam j x : ℂ) := fun _ _ => rfl
  choose g hg hgc _hgcusp using fun j => hc (Λ j)
  have hg1 : ∀ j n, qCoeff (g j) n = Λ j (qCoeff f n) := fun j n => by
    have := hg j 1 (one_mem _) n
    rwa [qCoeff_slash_one, qCoeff_slash_one] at this
  have hty : ∀ j, ModularForm.HasNebentypus ε (g j) := fun j =>
    hasNebentypus_of_coeff (Λ j) (fun d x => by
      rw [show ε d * x = (⟨ε d, hεF d⟩ : F) • x from rfl, hΛ, hΛ, map_smul]; rfl) (hg j) hf
  -- each `g j` is a `ℂ`-multiple of a form with coefficients in `ℤ[ε]`
  have hgspan : ∀ j, g j ∈ Submodule.span ℂ
      (nebentypusIntLattice N k ε : Set (ModularForm (Gamma1 N) k)) := fun j => by
    obtain ⟨D, hD, hDc⟩ := exists_nat_mul_mem_adjoin_fin ε (Λ j ∘ c) fun i => (lam j (c i)).2
    have hmem : (D : ℂ) • g j ∈ nebentypusIntLattice N k ε := by
      refine ⟨(ModularForm.typeSubmodule N k ε).smul_mem _ (hty j), fun n => ?_⟩
      rw [qCoeff_smul]
      have hle : AddSubgroup.closure (Set.range (Λ j ∘ c)) ≤
          (Algebra.adjoin ℤ (Set.range ε)).toSubring.toAddSubgroup.comap
            (AddMonoidHom.mulLeft (D : ℂ)) :=
        (AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hDc i)
      exact hle (hgc j n)
    have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have e : g j = (D : ℂ)⁻¹ • ((D : ℂ) • g j) := by rw [smul_smul, inv_mul_cancel₀ hD0, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
  -- `f = ∑ⱼ bⱼ gⱼ`, comparing coefficients
  have hfg : f = ∑ j, (b j : ℂ) • g j := by
    refine ModularFormClass.eq_of_forall_qCoeff_eq (one_mem_strictPeriods_Gamma1 N) fun n => ?_
    obtain ⟨g₀, hg₀, hg₀c, -⟩ := hc (AddMonoidHom.id ℂ)
    have hfn : qCoeff f n ∈ C := by
      have h₀ := hg₀ 1 (one_mem _) n
      rw [qCoeff_slash_one, qCoeff_slash_one, AddMonoidHom.id_apply] at h₀
      have hle : AddSubgroup.closure (Set.range c) ≤ C.toAddSubgroup :=
        (AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
      rw [← h₀]
      exact hle (hg₀c n)
    have hsum := congrArg Subtype.val (b.sum_repr ⟨qCoeff f n, hfn⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      IntermediateField.algebraMap_apply] at hsum
    change qCoeff f n = qCoeffLin n (∑ j, (b j : ℂ) • g j)
    simp only [map_sum, map_smul, smul_eq_mul]
    conv_lhs => rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (b j : ℂ) * qCoeff (g j) n
    rw [hg1, hΛ, mul_comm]
    congr 2
    have := congrArg (fun φ => φ ⟨qCoeff f n, hfn⟩) (hlam j)
    simpa [Module.Basis.coord_apply] using this.symm
  rw [hfg]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hgspan j)

variable {k : ℕ} {ε : DirichletCharacter ℂ N}

-- The forms of type `(k, ε)` with coefficients in `ℤ[ε]`, as a `ℤ`-submodule.
def latticeInt (k : ℤ) (ε : DirichletCharacter ℂ N) :
    Submodule ℤ (ModularForm (Gamma1 N) k) :=
  (nebentypusIntLattice N k ε).restrictScalars ℤ

-- The `ℂ`-linear endomorphisms preserving `latticeInt`, a `ℤ`-subalgebra.
def latticeStab (k : ℤ) (ε : DirichletCharacter ℂ N) :
    Subalgebra ℤ (Module.End ℂ (ModularForm (Gamma1 N) k)) where
  carrier := {t | ∀ v ∈ latticeInt k ε, t v ∈ latticeInt k ε}
  mul_mem' ha hb v hv := ha _ (hb v hv)
  add_mem' ha hb v hv := add_mem (ha v hv) (hb v hv)
  algebraMap_mem' z v hv := by
    simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ z hv

-- Restriction of a lattice-preserving endomorphism to the lattice.
noncomputable def restrictLattice (k : ℤ) (ε : DirichletCharacter ℂ N) :
    latticeStab k ε →ₗ[ℤ] Module.End ℤ (latticeInt k ε) where
  toFun t := ((t : Module.End ℂ (ModularForm (Gamma1 N) k)).restrictScalars ℤ).restrict t.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Evaluation of a lattice-preserving endomorphism at a form.
def evalLattice {k : ℤ} (f : ModularForm (Gamma1 N) k) :
    latticeStab k ε →ₗ[ℤ] ModularForm (Gamma1 N) k where
  toFun t := (t : Module.End ℂ (ModularForm (Gamma1 N) k)) f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The forms `t f`, `t` lattice-preserving, form a finitely generated `ℤ`-module when `f` lies in
-- the `ℂ`-span of the lattice: `t f` only depends on the restriction of `t` to the finite free
-- `ℤ`-module `latticeInt` (the type-`(k, ε)` analogue of main's
-- `CuspForm.HasIntegralStructure.moduleFinite_heckeAlgebra` for `Γ₀(N)`).
theorem finite_range_evalLattice {k : ℤ} {f : ModularForm (Gamma1 N) k}
    (hf : f ∈ Submodule.span ℂ (nebentypusIntLattice N k ε : Set (ModularForm (Gamma1 N) k))) :
    Module.Finite ℤ (LinearMap.range (evalLattice (ε := ε) f)) := by
  have : Module.Finite ℤ (latticeInt k ε) := nebentypusIntLattice_fg k ε
  have : Module.IsTorsionFree ℤ (latticeInt k ε) := ⟨fun r hr x y hxy => Subtype.ext <| by
    have h1 : r • (x : ModularForm (Gamma1 N) k) = r • (y : ModularForm (Gamma1 N) k) :=
      congrArg Subtype.val hxy
    rw [← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ] at h1
    exact smul_right_injective _ (Int.cast_ne_zero.mpr hr.ne_zero) h1⟩
  have : Module.Free ℤ (latticeInt k ε) := Module.free_of_finite_type_torsion_free'
  have hker : LinearMap.ker (restrictLattice k ε) ≤ LinearMap.ker (evalLattice (ε := ε) f) := by
    intro t ht
    have hzero : ∀ v ∈ latticeInt k ε, (t : Module.End ℂ (ModularForm (Gamma1 N) k)) v = 0 :=
      fun v hv => congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp ht) ⟨v, hv⟩)
    have hle : Submodule.span ℂ (nebentypusIntLattice N k ε : Set (ModularForm (Gamma1 N) k)) ≤
        LinearMap.ker (t : Module.End ℂ (ModularForm (Gamma1 N) k)) :=
      Submodule.span_le.mpr fun v hv => hzero v hv
    exact hle hf
  have : Module.Finite ℤ (latticeStab k ε ⧸ LinearMap.ker (restrictLattice k ε)) :=
    Module.Finite.equiv (restrictLattice k ε).quotKerEquivRange.symm
  rw [← Submodule.range_liftQ _ _ hker]
  infer_instance

-- The ring generated by the values of `ε` and the eigenvalues of `f` is a finitely generated
-- `ℤ`-module: each of its elements `c` has a lattice-preserving `t` with `t f = c f` (the diamond
-- scalars `ε(d)` and the Hecke operators `T_p`), and `c ↦ c f` is injective.
theorem fg_adjoin_eigenvalues (hk : 1 ≤ k) (h : ModularForm.HasIntegralStructureGamma1 N k)
    {f : ModularForm (Gamma1 N) (k : ℤ)} (hf0 : f ≠ 0) (hf : ModularForm.HasNebentypus ε f)
    {a : ℕ → ℂ}
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (p : ℂ) ^ ((k : ℤ) - 1) * (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ
      (Set.range ε ∪ {x | ∃ p, p.Prime ∧ ¬p ∣ N ∧ a p = x}))).FG := by
  set A := Algebra.adjoin ℤ (Set.range ε ∪ {x | ∃ p, p.Prime ∧ ¬p ∣ N ∧ a p = x})
  have hεR : ∀ d, ε d ∈ (Algebra.adjoin ℤ (Set.range ε)).toSubring :=
    fun d => Algebra.subset_adjoin ⟨d, rfl⟩
  let S : Subalgebra ℤ ℂ :=
    { carrier := {c | ∃ t : latticeStab (k : ℤ) ε, (t : Module.End ℂ _) f = c • f}
      mul_mem' := by
        rintro c₁ c₂ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
        exact ⟨t₁ * t₂, by
          change (t₁ : Module.End ℂ _) ((t₂ : Module.End ℂ _) f) = _
          rw [h₂, map_smul, h₁, smul_smul, mul_comm]⟩
      add_mem' := by
        rintro c₁ c₂ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
        exact ⟨t₁ + t₂, by
          change (t₁ : Module.End ℂ _) f + (t₂ : Module.End ℂ _) f = _
          rw [h₁, h₂, add_smul]⟩
      algebraMap_mem' z := ⟨algebraMap ℤ _ z, by simp [Int.cast_smul_eq_zsmul]⟩ }
  have hAS : A ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨d, rfl⟩ | ⟨p, hp, hpN, rfl⟩)
    · refine ⟨⟨ε d • 1, fun v hv => ?_⟩, by simp⟩
      change (⟨ε d, hεR d⟩ : (Algebra.adjoin ℤ (Set.range ε)).toSubring) • v ∈
        nebentypusIntLattice N k ε
      exact Submodule.smul_mem _ _ hv
    · refine ⟨⟨heckeFamily N k ε p, fun v hv =>
        heckeT_mem_lambdaIntegral hεR (isHeckeFamily_heckeFamily hk ε) hp hpN hv⟩, ?_⟩
      change heckeFamily N k ε p f = a p • f
      obtain ⟨-, hco⟩ := isHeckeFamily_heckeFamily hk ε p hp hpN f hf
      refine eq_of_qCoeff_eq fun n => ?_
      rw [hco n, heckeCoeff_eq_heckeSeq, qCoeff_smul, ← ha p hp hpN n, heckeSeq,
        show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast, mul_assoc]
  have hspan := mem_span_nebentypusIntLattice h hf
  have := finite_range_evalLattice (ε := ε) hspan
  let φ : Subalgebra.toSubmodule A →ₗ[ℤ] LinearMap.range (evalLattice (ε := ε) f) :=
    { toFun c := ⟨(c : ℂ) • f, by
        obtain ⟨t, ht⟩ := hAS c.2
        exact ⟨t, ht⟩⟩
      map_add' c₁ c₂ := Subtype.ext (add_smul _ _ _)
      map_smul' z c := Subtype.ext (smul_assoc z (c : ℂ) f) }
  have hφ : Function.Injective φ := fun c₁ c₂ h12 => by
    have := congrArg Subtype.val h12
    exact Subtype.ext (smul_left_injective ℂ hf0 this)
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective φ hφ)

/-- **The Hecke eigenvalues of an eigenform of type `(k, ε)` are algebraic integers of one number
field.** Assume the integral structure `ModularForm.HasIntegralStructureGamma1 N k`, with
$k \ge 1$. Let $f = \sum a_n q^n \ne 0$ be a modular form of type $(k, \varepsilon)$ on
$\Gamma_0(N)$ which is an eigenform of the Hecke operators $T_p$, $p \nmid N$, with eigenvalues
$a(p)$, in the form of its $q$-coefficients $a_{pn} + \varepsilon(p)\,p^{k-1} a_{n/p} = a(p)\,a_n$.
Then the $a(p)$ are algebraic integers, and some finite extension $K$ of $\mathbb{Q}$ in
$\mathbb{C}$ contains all of them together with the values of $\varepsilon$.

The forms of type $(k, \varepsilon)$ with coefficients in $\mathbb{Z}[\varepsilon]$ form a finite
free $\mathbb{Z}$-module $L$ whose $\mathbb{C}$-span contains $f$ (`mem_span_nebentypusIntLattice`),
stable under the $T_p$ and the scalars $\varepsilon(d)$. For $c$ in the ring generated by the
$a(p)$ and the $\varepsilon(d)$ there is a $\mathbb{C}$-linear $t$ preserving $L$ with
$t f = c f$, and $t f$ only depends on $t|_L \in \operatorname{End}_{\mathbb{Z}}(L)$, so that
ring is a finitely generated $\mathbb{Z}$-module (`fg_adjoin_eigenvalues`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 2.7, (2.7.3), and its proof, p. 512. -/
theorem exists_numberField_eigenvalues (hk : 1 ≤ k) (h : ModularForm.HasIntegralStructureGamma1 N k)
    {f : ModularForm (Gamma1 N) (k : ℤ)} (hf0 : f ≠ 0) (hf : ModularForm.HasNebentypus ε f)
    {a : ℕ → ℂ}
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (p : ℂ) ^ ((k : ℤ) - 1) * (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N → a p ∈ K ∧ IsIntegral ℤ (a p)) ∧ ∀ d, ε d ∈ K := by
  have hfg := fg_adjoin_eigenvalues hk h hf0 hf ha
  set A := Algebra.adjoin ℤ (Set.range ε ∪ {x | ∃ p, p.Prime ∧ ¬p ∣ N ∧ a p = x})
  have hint : ∀ x ∈ A, IsIntegral ℤ x := IsIntegral.of_mem_of_fg A hfg
  obtain ⟨s, hs⟩ := hfg
  have hsA : ∀ x ∈ (s : Set ℂ), x ∈ A := fun x hx => by
    have hx' : x ∈ Subalgebra.toSubmodule A := hs ▸ Submodule.subset_span hx
    exact hx'
  have : Finite (s : Set ℂ) := s.finite_toSet.to_subtype
  refine ⟨IntermediateField.adjoin ℚ (s : Set ℂ),
    IntermediateField.finiteDimensional_adjoin fun x hx => (hint x (hsA x hx)).tower_top, ?_⟩
  have hAK : ∀ x ∈ A, x ∈ IntermediateField.adjoin ℚ (s : Set ℂ) := fun x hx => by
    have hx' : x ∈ Submodule.span ℤ (s : Set ℂ) := hs.symm ▸ hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact IntermediateField.subset_adjoin ℚ _ hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul z y _ hy => exact zsmul_mem hy z
  have hmem : ∀ p, p.Prime → ¬p ∣ N → a p ∈ A := fun p hp hpN =>
    Algebra.subset_adjoin (Or.inr ⟨p, hp, hpN, rfl⟩)
  exact ⟨fun p hp hpN => ⟨hAK _ (hmem p hp hpN), hint _ (hmem p hp hpN)⟩,
    fun d => hAK _ (Algebra.subset_adjoin (Or.inl ⟨d, rfl⟩))⟩

end MetaMathlibExt.IntegralModelWeightOne
