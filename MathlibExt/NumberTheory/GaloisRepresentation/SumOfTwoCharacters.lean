/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.CyclotomicCharacter
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The Galois representation of a sum of two Dirichlet characters

For Dirichlet characters `ψ`, `ψ'` mod `N`, `N ≥ 1`, with values in a field `K`, this file defines

* `DirichletCharacter.galoisChar ψ : Gal(ℚ̄/ℚ) →* Kˣ`, the character `σ ↦ ψ(a)` for
  `σ ζ = ζ ^ a` on the `N`-th roots of unity, through Mathlib's `modularCyclotomicCharacter`;
* `DirichletCharacter.sumRep ψ ψ' ι ℓ j k : Gal(ℚ̄/ℚ) →* GL₂(E)`, the diagonal representation
  `ψ̃ ⊕ ψ̃' χ_ℓ^(k-1)`, with `χ_ℓ` the `ℓ`-adic cyclotomic character, `ι : K → E` and
  `j : ℤ_ℓ → E` ring homomorphisms to a field `E`;

and proves

* `DirichletCharacter.sumRep_spec`: `sumRep` is continuous when `E` is a topological ring and `j`
  is continuous, and semisimple; it is trivial on the elements fixing the roots of unity of order
  prime to a prime `p ∤ Nℓ`, and of trace `ψ(p) + ψ'(p) p^(k-1)` and determinant
  `ψ(p) ψ'(p) p^(k-1)` at the elements acting on those roots of unity as `ζ ↦ ζ ^ p`. This is the
  diagonal construction used in the Eisenstein case of Deligne–Serre's Remarque 6.2;
* `Matrix.GeneralLinearGroup.isSemisimpleModule_asModule_of_diagonal`: a representation by
  diagonal `2 × 2` matrices is semisimple;
* `Field.ellAdicCyclotomicCharacter_eq_natCast`: over a field `k` with `(ℓ : k) ≠ 0`,
  `χ_ℓ(σ) = a` when `σ` acts on the `ℓ`-power roots of unity as `ζ ↦ ζ ^ a`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Remarque 6.2, p. 521.
-/

@[expose] public section

set_option autoImplicit false

open Field

namespace Field

/-- **The `ℓ`-adic cyclotomic character from the action on roots of unity.** Let `k` be a field and
`ℓ` a prime with `(ℓ : k) ≠ 0`. If `σ ∈ G_k` acts on every `ℓ`-power root of unity of the algebraic
closure as `ζ ↦ ζ ^ a` for a natural number `a`, then `χ_ℓ(σ) = a`. -/
theorem ellAdicCyclotomicCharacter_eq_natCast (k : Type*) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) {a : ℕ}
    (h : ∀ (n : ℕ) (ζ : AlgebraicClosure k), ζ ^ ℓ ^ n = 1 → σ ζ = ζ ^ a) :
    (ellAdicCyclotomicCharacter k ℓ σ : ℤ_[ℓ]) = a := by
  refine (eq_ellAdicCyclotomicCharacter k ℓ hℓ σ a fun n ζ hζ => ?_).symm
  rw [h n ζ hζ, map_natCast, ZMod.val_natCast]
  exact pow_eq_pow_mod a hζ

end Field

namespace Matrix.GeneralLinearGroup

variable {E G : Type*} [Field E] [Monoid G]

/- The vectors of the module of `ρ` supported on the coordinate `i`, a `k[G]`-submodule when every
`ρ g` is diagonal. -/
private def coordLine (ρ : G →* GL (Fin 2) E)
    (hρ : ∀ g i i', i ≠ i' → (ρ g : Matrix (Fin 2) (Fin 2) E) i i' = 0) (i : Fin 2) :
    Submodule (MonoidAlgebra E G) (Representation.asModule ((stdRep (Fin 2) E).comp ρ)) where
  carrier := {x | ∀ i', i' ≠ i →
    Representation.asModuleEquiv ((stdRep (Fin 2) E).comp ρ) x i' = 0}
  add_mem' := fun {x y} hx hy i' hi' => by
    simp only [Set.mem_ofPred_eq, map_add, Pi.add_apply] at hx hy ⊢
    rw [hx i' hi', hy i' hi', add_zero]
  zero_mem' := fun i' _ => by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq, Representation.asModuleEquiv_map_smul] at hx ⊢
    induction r using MonoidAlgebra.induction_linear with
    | zero => intro i' _; simp
    | add r r' hr hr' => intro i' hi'; simp only [map_add, LinearMap.add_apply, Pi.add_apply,
        hr i' hi', hr' i' hi', add_zero]
    | single g a =>
      intro i' hi'
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, Pi.smul_apply,
        MonoidHom.comp_apply, stdRep_apply]
      fin_cases i <;> fin_cases i' <;> simp_all [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **A diagonal representation is semisimple.** Let `E` be a field, `G` a monoid and
`ρ : G →* GL₂(E)`. If every `ρ g`, `g ∈ G`, is a diagonal matrix, the `E[G]`-module of
`(stdRep (Fin 2) E).comp ρ` is semisimple. -/
theorem isSemisimpleModule_asModule_of_diagonal (ρ : G →* GL (Fin 2) E)
    (hρ : ∀ g i i', i ≠ i' → (ρ g : Matrix (Fin 2) (Fin 2) E) i i' = 0) :
    IsSemisimpleModule (MonoidAlgebra E G)
      (Representation.asModule ((stdRep (Fin 2) E).comp ρ)) := by
  classical
  set e := Representation.asModuleEquiv ((stdRep (Fin 2) E).comp ρ)
  have hmem : ∀ i (c : E), e.symm (Pi.single i c) ∈ coordLine ρ hρ i := fun i c i' hi' => by
    rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hi']
  have hsimple : ∀ i, IsSimpleModule (MonoidAlgebra E G) (coordLine ρ hρ i) := fun i => by
    refine isSimpleModule_iff_isAtom.2 ⟨fun h => ?_, fun Q hQ => ?_⟩
    · have h1 := hmem i 1
      rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h1
      exact (one_ne_zero : (1 : E) ≠ 0) (by simpa using congrFun h1 i)
    · by_contra hne
      obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hxL := hQ.le hxQ
      have hxi : e x i ≠ 0 := fun h0 => hx0 (e.injective (by
        ext i'
        by_cases hi' : i' = i
        · rw [hi', h0, map_zero, Pi.zero_apply]
        · rw [hxL i' hi', map_zero, Pi.zero_apply]))
      refine hQ.2 fun y hy => ?_
      have hyx : y = (e y i / e x i) • x := e.injective (by
        ext i'
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hi' : i' = i
        · rw [hi', div_mul_cancel₀ _ hxi]
        · rw [hy i' hi', hxL i' hi', mul_zero])
      rw [hyx]
      exact Q.smul_of_tower_mem _ hxQ
  refine IsSemisimpleModule.of_sSup_simples_eq_top (eq_top_iff.2 fun x _ => ?_)
  have hx : x = e.symm (Pi.single 0 (e x 0)) + e.symm (Pi.single 1 (e x 1)) := e.injective (by
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    ext i'
    fin_cases i' <;> simp)
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.mem_sSup_of_mem (hsimple 0) (hmem 0 _))
    (Submodule.mem_sSup_of_mem (hsimple 1) (hmem 1 _))

end Matrix.GeneralLinearGroup

namespace DirichletCharacter

/- The algebraic closure of `ℚ`. -/
local notation "Qbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N]

private theorem pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {ζ : M} {m : ℕ} (hζ : ζ ^ m = 1)
    (a : ℕ) : ζ ^ (a % m) = ζ ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hζ, one_pow, one_mul]

-- The action of `Gal(ℚ̄/ℚ)` on the `N`-th roots of unity, `σ ζ = ζ ^ a`, as `a ∈ (ℤ/N)ˣ`.
noncomputable def galoisModN : (Qbar ≃ₐ[ℚ] Qbar) →* (ZMod N)ˣ where
  toFun σ := modularCyclotomicCharacter Qbar
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity Qbar N) σ.toRingEquiv
  map_one' := map_one (modularCyclotomicCharacter Qbar _)
  map_mul' σ τ := map_mul (modularCyclotomicCharacter Qbar _) σ.toRingEquiv τ.toRingEquiv

-- The defining property of `galoisModN N`: `σ ζ = ζ ^ a` for `ζ ^ N = 1`.
theorem galoisModN_spec (σ : Qbar ≃ₐ[ℚ] Qbar) {ζ : Qbar} (hζ : ζ ^ N = 1) :
    σ ζ = ζ ^ ((galoisModN N σ : ZMod N)).val := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hζ
    exact zero_ne_one hζ
  have hmem : Units.mk0 ζ hζ0 ∈ rootsOfUnity N Qbar := by
    rw [mem_rootsOfUnity]
    ext
    simpa using hζ
  exact modularCyclotomicCharacter.spec Qbar _ σ.toRingEquiv hmem

-- Uniqueness: `galoisModN N σ` is the class `c` with `σ ζ = ζ ^ c` for all `ζ ^ N = 1`.
theorem eq_galoisModN (σ : Qbar ≃ₐ[ℚ] Qbar) {c : ZMod N}
    (h : ∀ ζ : Qbar, ζ ^ N = 1 → σ ζ = ζ ^ c.val) : c = galoisModN N σ :=
  modularCyclotomicCharacter.unique Qbar _ σ.toRingEquiv fun t ht => h t (by
    rw [mem_rootsOfUnity] at ht
    simpa using congrArg Units.val ht)

-- `galoisModN N` is trivial on an open subgroup: the elements fixing the `N`-th roots of unity.
theorem exists_isOpen_forall_galoisModN_eq_one :
    ∃ H : Subgroup ((Qbar ≃ₐ[ℚ] Qbar)), IsOpen (H : Set ((Qbar ≃ₐ[ℚ] Qbar))) ∧
      ∀ τ ∈ H, galoisModN N τ = 1 := by
  classical
  let S : Set Qbar := ((Polynomial.nthRoots N (1 : Qbar)).toFinset : Set Qbar)
  have hS : ∀ ζ : Qbar, ζ ^ N = 1 → ζ ∈ IntermediateField.adjoin ℚ S := fun ζ hζ =>
    IntermediateField.subset_adjoin ℚ S (by
      simp only [S, Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_nthRoots (NeZero.pos N)).2 hζ)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨(IntermediateField.adjoin ℚ S).fixingSubgroup,
    IntermediateField.fixingSubgroup_isOpen _, fun τ hτ => ?_⟩
  let τ' : Qbar ≃ₐ[ℚ] Qbar := τ
  have hτ' : ∀ x ∈ IntermediateField.adjoin ℚ S, τ' x = x :=
    (IntermediateField.mem_fixingSubgroup_iff _ τ').1 hτ
  have h1 := eq_galoisModN N τ' (c := (galoisModN N 1 : ZMod N)) fun ζ hζ => by
    rw [hτ' ζ (hS ζ hζ)]
    exact galoisModN_spec N (1 : Qbar ≃ₐ[ℚ] Qbar) hζ
  rw [map_one] at h1
  exact (Units.ext h1).symm

-- A function constant on the left cosets of an open subgroup of `Gal(ℚ̄/ℚ)` is continuous.
private theorem continuous_of_forall_mul_eq {X : Type*} [TopologicalSpace X]
    {f : (Qbar ≃ₐ[ℚ] Qbar) → X} {H : Subgroup ((Qbar ≃ₐ[ℚ] Qbar))}
    (hH : IsOpen (H : Set ((Qbar ≃ₐ[ℚ] Qbar)))) (hf : ∀ σ, ∀ τ ∈ H, f (σ * τ) = f σ) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun σ => ?_
  have hU : (fun t => σ * t) '' (H : Set ((Qbar ≃ₐ[ℚ] Qbar))) ∈ nhds σ :=
    (isOpenMap_mul_left σ _ hH).mem_nhds ⟨1, H.one_mem, mul_one σ⟩
  exact (continuousAt_const (y := f σ)).congr
    (Filter.eventually_of_mem hU (by rintro _ ⟨t, ht, rfl⟩; exact (hf σ t ht).symm))

variable {N} {K : Type*} [Field K]

/-- **The Galois character of a Dirichlet character.** For a Dirichlet character `ψ` mod `N`, `N ≥
1`, with values in a field `K`, the character `ψ̃ : Gal(ℚ̄/ℚ) → Kˣ` that sends `σ` to `ψ(a)`, where
`a ∈ (ℤ/N)ˣ` is the class with `σ ζ = ζ ^ a` for every `N`-th root of unity `ζ` of `ℚ̄`: `ψ`
composed with `Gal(ℚ̄/ℚ) → Gal(ℚ(ζ_N)/ℚ) ≅ (ℤ/N)ˣ`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup.
(4) 7 (1974), 507–530, Remarque 6.2, p. 521, for the representations of degree `1` of an
Eisenstein series. -/
noncomputable def galoisChar (ψ : DirichletCharacter K N) : (Qbar ≃ₐ[ℚ] Qbar) →* Kˣ :=
  ψ.toUnitHom.comp (galoisModN N)

-- `ψ̃(σ) = ψ(a)` when `σ` acts on the `N`-th roots of unity as `ζ ↦ ζ ^ a`.
theorem galoisChar_apply_of_pow (ψ : DirichletCharacter K N) (σ : Qbar ≃ₐ[ℚ] Qbar) {a : ℕ}
    (h : ∀ ζ : Qbar, ζ ^ N = 1 → σ ζ = ζ ^ a) :
    (ψ.galoisChar σ : K) = ψ a := by
  have hc := eq_galoisModN N σ (c := (a : ZMod N)) fun ζ hζ => by
    rw [h ζ hζ, ZMod.val_natCast, pow_mod_of_pow_eq_one hζ]
  change (ψ.toUnitHom (galoisModN N σ) : K) = _
  rw [MulChar.coe_toUnitHom, ← hc]

-- The `ℓ`-adic cyclotomic character `χ_ℓ`, on `Gal(ℚ̄/ℚ)`.
noncomputable def cyclotomicChar (ℓ : ℕ) [Fact ℓ.Prime] : (Qbar ≃ₐ[ℚ] Qbar) →* ℤ_[ℓ]ˣ where
  toFun σ := ellAdicCyclotomicCharacter ℚ ℓ σ
  map_one' := map_one (ellAdicCyclotomicCharacter ℚ ℓ)
  map_mul' σ τ := map_mul (ellAdicCyclotomicCharacter ℚ ℓ) σ τ

variable {E : Type*} [Field E]

/-- The representation `ψ ⊕ ψ' χ_ℓ^(k-1)` of `Gal(ℚ̄/ℚ)` in `GL₂(E)`, for Dirichlet characters
`ψ ψ'` mod `N`, `N ≥ 1`, with values in a field `K`, a ring homomorphism `ι : K → E` to a field
`E`, the `ℓ`-adic cyclotomic character `χ_ℓ`, a ring homomorphism `j : ℤ_ℓ → E` and `k : ℕ`: the
diagonal matrix with entries `ι (ψ̃ σ)` and `ι (ψ̃' σ) j (χ_ℓ σ)^(k-1)`, where `ψ̃ = galoisChar ψ`
and `k - 1` is natural subtraction (the twist is trivial for `k = 0`). -/
noncomputable def sumRep (ψ ψ' : DirichletCharacter K N) (ι : K →+* E) (ℓ : ℕ) [Fact ℓ.Prime]
    (j : ℤ_[ℓ] →+* E) (k : ℕ) : (Qbar ≃ₐ[ℚ] Qbar) →* GL (Fin 2) E :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) E).toMonoidHom).comp
    (MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.pi
      ![(Units.map ι.toMonoidHom).comp ψ.galoisChar,
        (Units.map ι.toMonoidHom).comp ψ'.galoisChar *
          ((Units.map j.toMonoidHom).comp (cyclotomicChar ℓ)) ^ (k - 1)]))

-- The matrix of `sumRep ψ ψ' ι ℓ j k σ`.
theorem coe_sumRep (ψ ψ' : DirichletCharacter K N) (ι : K →+* E) (ℓ : ℕ) [Fact ℓ.Prime]
    (j : ℤ_[ℓ] →+* E) (k : ℕ) (σ : (Qbar ≃ₐ[ℚ] Qbar)) :
    (sumRep ψ ψ' ι ℓ j k σ : Matrix (Fin 2) (Fin 2) E) =
      Matrix.diagonal ![ι (ψ.galoisChar σ),
        ι (ψ'.galoisChar σ) * j (cyclotomicChar ℓ σ) ^ (k - 1)] := by
  ext i i'
  fin_cases i <;> fin_cases i' <;> rfl

-- **Trace and determinant at a Frobenius element.** Let `p ≠ ℓ` be a prime not dividing `N`
-- and `σ ∈ Gal(ℚ̄/ℚ)` act on the roots of unity of order prime to `p` as `ζ ↦ ζ ^ p`. Then the
-- trace of `sumRep ψ ψ' ι ℓ j k σ` is `ι (ψ p) + ι (ψ' p) p^(k-1)` and its determinant is
-- `ι (ψ p ψ' p) p^(k-1)`.
theorem trace_det_sumRep (ψ ψ' : DirichletCharacter K N) (ι : K →+* E) (ℓ : ℕ) [Fact ℓ.Prime]
    (j : ℤ_[ℓ] →+* E) (k : ℕ) {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) (hpℓ : p ≠ ℓ)
    (σ : Qbar ≃ₐ[ℚ] Qbar)
    (hσ : ∀ (m : ℕ) (ζ : Qbar), p.Coprime m → ζ ^ m = 1 → σ ζ = ζ ^ p) :
    Matrix.trace (sumRep ψ ψ' ι ℓ j k σ : Matrix (Fin 2) (Fin 2) E) =
        ι (ψ p) + ι (ψ' p) * (p : E) ^ (k - 1) ∧
      Matrix.det (sumRep ψ ψ' ι ℓ j k σ : Matrix (Fin 2) (Fin 2) E) =
        ι (ψ p * ψ' p) * (p : E) ^ (k - 1) := by
  have hN : ∀ ζ : Qbar, ζ ^ N = 1 → σ ζ = ζ ^ p := fun ζ hζ =>
    hσ N ζ ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)).symm) hζ
  have hℓ : ∀ (n : ℕ) (ζ : Qbar), ζ ^ ℓ ^ n = 1 → σ ζ = ζ ^ p := fun n ζ hζ =>
    hσ (ℓ ^ n) ζ (Nat.Coprime.pow_right n
      ((Nat.coprime_primes hp (Fact.out : ℓ.Prime)).2 hpℓ)) hζ
  have h1 := galoisChar_apply_of_pow ψ σ hN
  have h2 := galoisChar_apply_of_pow ψ' σ hN
  have h3 : (cyclotomicChar ℓ σ : ℤ_[ℓ]) = p := ellAdicCyclotomicCharacter_eq_natCast ℚ ℓ
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) σ hℓ
  rw [coe_sumRep, Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, h2, h3, map_natCast j p, map_mul]
  exact ⟨rfl, by ring⟩

-- **Unramified outside `Nℓ`.** Let `p ≠ ℓ` be a prime not dividing `N`. Then
-- `sumRep ψ ψ' ι ℓ j k` is trivial on every `σ ∈ Gal(ℚ̄/ℚ)` fixing the roots of unity of order
-- prime to `p`, in particular on the inertia groups at `p`.
theorem sumRep_eq_one (ψ ψ' : DirichletCharacter K N) (ι : K →+* E) (ℓ : ℕ) [Fact ℓ.Prime]
    (j : ℤ_[ℓ] →+* E) (k : ℕ) {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) (hpℓ : p ≠ ℓ)
    (σ : Qbar ≃ₐ[ℚ] Qbar) (hσ : ∀ (m : ℕ) (ζ : Qbar), p.Coprime m → ζ ^ m = 1 → σ ζ = ζ) :
    sumRep ψ ψ' ι ℓ j k σ = 1 := by
  have hN : ∀ ζ : Qbar, ζ ^ N = 1 → σ ζ = ζ ^ 1 := fun ζ hζ => by
    rw [pow_one]
    exact hσ N ζ ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)).symm) hζ
  have hℓ : ∀ (n : ℕ) (ζ : Qbar), ζ ^ ℓ ^ n = 1 → σ ζ = ζ ^ 1 := fun n ζ hζ => by
    rw [pow_one]
    exact hσ (ℓ ^ n) ζ (Nat.Coprime.pow_right n
      ((Nat.coprime_primes hp (Fact.out : ℓ.Prime)).2 hpℓ)) hζ
  have h1 := galoisChar_apply_of_pow ψ σ hN
  have h2 := galoisChar_apply_of_pow ψ' σ hN
  have h3 : (cyclotomicChar ℓ σ : ℤ_[ℓ]) = (1 : ℕ) := ellAdicCyclotomicCharacter_eq_natCast ℚ ℓ
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) σ hℓ
  refine Units.ext ?_
  rw [coe_sumRep, h1, h2, h3]
  simp only [Nat.cast_one, map_one, one_pow, mul_one, Units.val_one]
  rw [← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> rfl

-- `σ ↦ ι (ψ̃ σ)` is continuous for the Krull topology: it is constant on the cosets of the
-- subgroup fixing the `N`-th roots of unity.
theorem continuous_galoisChar (ψ : DirichletCharacter K N) {X : Type*} [TopologicalSpace X]
    (f : K → X) : Continuous fun σ : Qbar ≃ₐ[ℚ] Qbar => f (ψ.galoisChar σ) := by
  obtain ⟨H, hH, hH1⟩ := exists_isOpen_forall_galoisModN_eq_one N
  refine continuous_of_forall_mul_eq hH fun σ τ hτ => ?_
  change f (ψ.toUnitHom (galoisModN N (σ * τ)) : K) = f (ψ.toUnitHom (galoisModN N σ) : K)
  rw [map_mul, hH1 τ hτ, mul_one]

-- **Continuity.** For a topological field `E` and a continuous `j : ℤ_ℓ → E`, the
-- representation `sumRep ψ ψ' ι ℓ j k` is continuous for the Krull topology on `Gal(ℚ̄/ℚ)`.
theorem continuous_sumRep [TopologicalSpace E] [IsTopologicalRing E]
    (ψ ψ' : DirichletCharacter K N) (ι : K →+* E) (ℓ : ℕ) [Fact ℓ.Prime] (j : ℤ_[ℓ] →+* E)
    (hj : Continuous j) (k : ℕ) : Continuous (sumRep ψ ψ' ι ℓ j k) := by
  have hval : Continuous fun σ => (sumRep ψ ψ' ι ℓ j k σ : Matrix (Fin 2) (Fin 2) E) := by
    simp_rw [coe_sumRep]
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_galoisChar ψ (fun x => ι x)
    · refine (continuous_galoisChar ψ' (fun x => ι x)).mul ((hj.comp ?_).pow _)
      exact Units.continuous_val.comp (continuous_ellAdicCyclotomicCharacter ℚ ℓ)
  refine Units.continuous_iff.2 ⟨hval, ?_⟩
  simp_rw [← map_inv]
  exact hval.comp continuous_inv

-- **Semisimplicity.** The `E[Gal(ℚ̄/ℚ)]`-module of `sumRep ψ ψ' ι ℓ j k`, a direct sum of two
-- characters, is semisimple.
theorem isSemisimpleModule_sumRep (ψ ψ' : DirichletCharacter K N) (ι : K →+* E) (ℓ : ℕ)
    [Fact ℓ.Prime] (j : ℤ_[ℓ] →+* E) (k : ℕ) :
    IsSemisimpleModule (MonoidAlgebra E (Qbar ≃ₐ[ℚ] Qbar))
      (Representation.asModule ((Matrix.GeneralLinearGroup.stdRep (Fin 2) E).comp
        (sumRep ψ ψ' ι ℓ j k))) :=
  Matrix.GeneralLinearGroup.isSemisimpleModule_asModule_of_diagonal _ fun σ i i' h => by
    rw [coe_sumRep, Matrix.diagonal_apply_ne _ h]

/-- **The representation of a sum of two characters.** Let `ψ` and `ψ'` be Dirichlet characters mod
`N`, `N ≥ 1`, with values in a field `K`, `ι : K → E` a ring homomorphism to a topological field `E`
(for example the completion `K_λ` of a number field `K` at a finite place `λ` above `ℓ`), and `j :
ℤ_ℓ → E` a continuous ring homomorphism. Let `ψ̃ : Gal(ℚ̄/ℚ) → Kˣ` be `ψ` composed with the action
`σ ζ = ζ ^ a` of `Gal(ℚ̄/ℚ)` on the `N`-th roots of unity, `a ∈ (ℤ/N)ˣ`, and `χ_ℓ` the `ℓ`-adic
cyclotomic character. Then `ρ = ψ̃ ⊕ ψ̃' χ_ℓ^(k-1) : Gal(ℚ̄/ℚ) → GL₂(E)` (`sumRep`)

* is continuous for the Krull topology;
* is semisimple: its `E[Gal(ℚ̄/ℚ)]`-module is semisimple;
* for every prime `p ∤ N` with `p ≠ ℓ`, is trivial on every `σ` fixing the roots of unity of
  order prime to `p`; in particular `ρ` is unramified outside `Nℓ`, since the inertia groups at
  `p` fix those roots of unity
  (`ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn`);
* for every such `p` and every `σ` acting on the roots of unity of order prime to `p` in `ℚ̄` as
  `ζ ↦ ζ ^ p`, has trace `ι(ψ(p)) + ι(ψ'(p)) p^(k-1)` and determinant `ι(ψ(p) ψ'(p)) p^(k-1)`. An
  arithmetic Frobenius element at `p` acts as `x ↦ x ^ p` in a residue field above `p`; lifting
  that action to the roots of unity in `ℚ̄` is not part of this statement.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup.
(4) 7 (1974), 507–530, Remarque 6.2, p. 521, for the representation of an Eisenstein series as a
direct sum of two representations of degree `1`. -/
theorem sumRep_spec [TopologicalSpace E] [IsTopologicalRing E] (ψ ψ' : DirichletCharacter K N)
    (ι : K →+* E) (ℓ : ℕ) [Fact ℓ.Prime] (j : ℤ_[ℓ] →+* E) (hj : Continuous j) (k : ℕ) :
    Continuous (sumRep ψ ψ' ι ℓ j k) ∧
      IsSemisimpleModule (MonoidAlgebra E (Qbar ≃ₐ[ℚ] Qbar))
        (Representation.asModule ((Matrix.GeneralLinearGroup.stdRep (Fin 2) E).comp
          (sumRep ψ ψ' ι ℓ j k))) ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ N → p ≠ ℓ →
        (∀ σ : Qbar ≃ₐ[ℚ] Qbar, (∀ (m : ℕ) (ζ : Qbar), p.Coprime m → ζ ^ m = 1 → σ ζ = ζ) →
          sumRep ψ ψ' ι ℓ j k σ = 1) ∧
        ∀ σ : Qbar ≃ₐ[ℚ] Qbar, (∀ (m : ℕ) (ζ : Qbar), p.Coprime m → ζ ^ m = 1 → σ ζ = ζ ^ p) →
          Matrix.trace (sumRep ψ ψ' ι ℓ j k σ : Matrix (Fin 2) (Fin 2) E) =
              ι (ψ p) + ι (ψ' p) * (p : E) ^ (k - 1) ∧
            Matrix.det (sumRep ψ ψ' ι ℓ j k σ : Matrix (Fin 2) (Fin 2) E) =
              ι (ψ p * ψ' p) * (p : E) ^ (k - 1) :=
  ⟨continuous_sumRep ψ ψ' ι ℓ j hj k, isSemisimpleModule_sumRep ψ ψ' ι ℓ j k,
    fun _ hp hpN hpℓ => ⟨fun σ hσ => sumRep_eq_one ψ ψ' ι ℓ j k hp hpN hpℓ σ hσ,
      fun σ hσ => trace_det_sumRep ψ ψ' ι ℓ j k hp hpN hpℓ σ hσ⟩⟩

end DirichletCharacter
