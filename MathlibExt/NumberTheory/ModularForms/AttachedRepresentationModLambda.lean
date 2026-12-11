/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep
public import MathlibExt.NumberTheory.ModularForms.CongruentFormsEigenvalues
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Eigenforms modulo `λ` with congruent eigenvalues have the same representations modulo `λ`

* `MetaMathlibExt.DeligneSerre67.IsDatum`, `MetaMathlibExt.DeligneSerre67.IsAttached`: local-ring
  versions of the data of Deligne–Serre's Théorème 6.7 and of the representations modulo `λ`
  attached to them (see Conventions).
* `MetaMathlibExt.DeligneSerre67.kf_eq_and_isAttached_iff`, `inMax_e_sub_e`,
  `isDatum_of_congruent`: Deligne–Serre's reduction §6.8 over one local ring.

## Conventions

The definitions take the local subring `O ⊂ ℂ`, the level `N` and a natural number `ℓ` as
independent parameters; `ℓ` enters them only through the primes `p ∤ Nℓ`. They are Deligne–Serre's
notions for a number-field datum: `N ≥ 1`, `O` the valuation ring of a finite place `λ` above the
prime `ℓ` of a number field `K` containing the coefficients of `f` and the values of `ε`. For a
general local subring (for example `ℤ[t]` localised at `(3)`, `t` transcendental, with the form
`t·Δ`) the coefficients need not lie in a number field.
The definitions do not impose this, and the theorems assume less. `kf_eq_and_isAttached_iff`
assumes only `(ℓ : O) ∈ 𝔪`, which says that the residue characteristic divides `ℓ` (for
`O = ℤ_(3)` it holds for `ℓ = 6` and for `ℓ = 0`); `inMax_e_sub_e` also assumes that `ℓ` is prime,
and then `ℓ` is the residue characteristic. Neither assumes `N ≥ 1`. Without `(ℓ : O) ∈ 𝔪`, a
datum need not have an attached representation: for `O = ℤ_(q)` with a prime `q ∤ Nℓ` and
`k ≥ 2`, the determinant condition at `p = q` cannot hold.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, doi:10.24033/asens.1277: formula (1.6.1), p. 509; §6.6 and Théorème 6.7,
  pp. 521–522; §6.8, p. 522.
-/

@[expose] public section


set_option autoImplicit false

open CongruenceSubgroup ModularFormClass

namespace MetaMathlibExt.DeligneSerre67

open CongruentForms

-- The absolute Galois group `Gal(ℚ̄/ℚ)`, as the `ℚ`-algebra automorphisms of `AlgebraicClosure ℚ`,
-- with its Krull topology (the type of Mathlib's `Field.absoluteGaloisGroup ℚ`).
local notation "GQ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

variable (O : Subring ℂ) [IsLocalRing O] (N ℓ : ℕ)

/-- The expression of Deligne–Serre's formula (1.6.1), `a_{pn}(f) + ε(p) p^(k-1) a_{n/p}(f)`, the
second term present only when `p ∣ n`. For `f` of type `(k, ε)` with `k ≥ 1` and a prime `p ∤ N`
it is the coefficient of `q^n` in `f | T_p`; the definition assumes none of this (at `k = 0` the
exponent `k - 1` is truncated to `0`).

Source: Deligne–Serre, (1.6.1), p. 509. -/
noncomputable def heckeCoeff {k : ℕ} (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) (k : ℤ)) (p n : ℕ) : ℂ :=
  qCoeff f (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
    (if p ∣ n then qCoeff f (n / p) else 0)

/-- **A datum in the local-ring sense.** `IsDatum O N ℓ k ε f a` says: `k ≥ 1`; the values of `ε`
lie in `O`; `f` is a modular form of type `(k, ε)` on `Γ₀(N)` (`ModularForm.HasNebentypus`) whose
`q`-coefficients lie in `O`; `f ≢ 0` modulo the maximal ideal `𝔪` of `O`; and `f` is an
eigenvector of the `T_p` modulo `𝔪` for the primes `p ∤ Nℓ`, with eigenvalues `a p` in the
residue field: the residue of `heckeCoeff N ε f p n` is `a p` times that of `a_n(f)`, for all `n`.

This is the local-ring version of the hypothesis of Deligne–Serre's Théorème 6.7 (§6.6); it is
that hypothesis for a number-field datum as in the module documentation.

Source: Deligne–Serre, §6.6 and Théorème 6.7, pp. 521–522. -/
def IsDatum (k : ℕ) (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) (k : ℤ))
    (a : ℕ → IsLocalRing.ResidueField O) : Prop :=
  1 ≤ k ∧ (∀ d, ε d ∈ O) ∧ ModularForm.HasNebentypus ε f ∧ (∀ n, qCoeff f n ∈ O) ∧
    (∃ n, ¬InMax O (qCoeff f n)) ∧
    ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → ∀ n, ∃ y z : O, (y : ℂ) = heckeCoeff N ε f p n ∧
      (z : ℂ) = qCoeff f n ∧ IsLocalRing.residue O y = a p * IsLocalRing.residue O z

/-- **The field `k_f`.** The subfield of the residue field of `O` generated, for the primes
`p ∤ Nℓ`, by the `a p` and the residues of those `ε(p)` that lie in `O`. When the values of `ε` lie
in `O`, as in `IsDatum`, these are the residues of all the `ε(p)`, and `kf` is Deligne–Serre's
`k_f` for a number-field datum as in the module documentation (taking the
`ε(p)` only for `p ∤ Nℓ` loses nothing, since every unit class modulo `N` contains such primes).

Source: Deligne–Serre, Théorème 6.7, p. 522. -/
noncomputable def kf (ε : DirichletCharacter ℂ N) (a : ℕ → IsLocalRing.ResidueField O) :
    Subfield (IsLocalRing.ResidueField O) :=
  Subfield.closure {x | ∃ p : ℕ, p.Prime ∧ ¬p ∣ N * ℓ ∧
    (x = a p ∨ ∃ y : O, (y : ℂ) = ε (p : ZMod N) ∧ x = IsLocalRing.residue O y)}

/-- **A representation attached to `(k, ε, (a_p))`.** `IsAttached O N ℓ k ε a ρ ι`, for a field `F`
with an embedding `ι : F → k_λ` (the residue field of `O`) and `ρ : GQ →* GL₂(F)`, says:
* `ι` identifies `F` with `k_f` (`kf`);
* `ρ` is semisimple: `F²` is a semisimple module over the group algebra `F[GQ]`, through the
  representation `(Matrix.GeneralLinearGroup.stdRep (Fin 2) F).comp ρ`, in which `σ` acts on
  column vectors by `v ↦ ρ(σ) *ᵥ v`. By Mathlib's
  `Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule`, this is
  `Representation.IsSemisimpleRepresentation` of that representation;
* the kernel of `ρ` is open, that is `ρ` is continuous for the discrete topology on `GL₂(F)`;
* for every prime `p ∤ Nℓ` and every maximal ideal `𝔭` of `ℤ̄` over `p`, `ρ` is trivial on the
  inertia group of `𝔭`, and every arithmetic Frobenius element `σ` at `𝔭` has
  `ι(Tr ρ(σ)) = a p` and `ι(det ρ(σ))` equal to the residue of `ε(p) p^(k-1)` (6.7.1); this can
  hold only when `ε(p) p^(k-1)` lies in `O`, as it does when the values of `ε` lie in `O`.

These are the local-ring versions of Deligne–Serre's conditions; they are those conditions for a
number-field datum as in the module documentation.

Source: Deligne–Serre, Théorème 6.7 and (6.7.1), p. 522. -/
def IsAttached (k : ℕ) (ε : DirichletCharacter ℂ N) (a : ℕ → IsLocalRing.ResidueField O)
    {F : Type*} [Field F] (ρ : GQ →* GL (Fin 2) F) (ι : F →+* IsLocalRing.ResidueField O) :
    Prop :=
  Set.range ι = kf O N ℓ ε a ∧
    IsSemisimpleModule (MonoidAlgebra F GQ)
      (Representation.asModule ((Matrix.GeneralLinearGroup.stdRep (Fin 2) F).comp ρ)) ∧
    IsOpen (ρ.ker : Set GQ) ∧
    ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} →
        (∀ σ ∈ 𝔭.inertia GQ, ρ σ = 1) ∧
        ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          ι (ρ σ : Matrix (Fin 2) (Fin 2) F).trace = a p ∧
          ∃ y : O, (y : ℂ) = ε (p : ZMod N) * (p : ℂ) ^ (k - 1) ∧
            ι (ρ σ : Matrix (Fin 2) (Fin 2) F).det = IsLocalRing.residue O y

variable {O N ℓ}

-- `ε(p) p^(k-1)` lies in `O` when the values of `ε` do.
omit [IsLocalRing O] in
theorem mem_e {k : ℕ} {ε : DirichletCharacter ℂ N} (hε : ∀ d, ε d ∈ O) (p : ℕ) :
    ε (p : ZMod N) * (p : ℂ) ^ (k - 1) ∈ O :=
  O.mul_mem (hε _) (O.pow_mem (by simp) _)

-- Two elements of `O` congruent modulo `𝔪` have the same residue.
theorem residue_eq_of_inMax {y y' : O} (h : InMax O ((y : ℂ) - y')) :
    IsLocalRing.residue O y = IsLocalRing.residue O y' := by
  obtain ⟨m, hm, hmy⟩ := h
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  convert hm using 1
  exact Subtype.ext (by rw [hmy]; push_cast; ring)

-- A prime `p ≠` the residue characteristic is a unit modulo `𝔪`.
theorem residue_natCast_ne_zero (hℓ : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) {p : ℕ}
    (hp : p.Prime) (hpℓ : ¬p ∣ ℓ) : IsLocalRing.residue O (p : O) ≠ 0 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff]
  intro hpm
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * p + b * ℓ = 1 :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hpℓ)
  apply (IsLocalRing.maximalIdeal.isMaximal O).ne_top
  rw [Ideal.eq_top_iff_one]
  have : ((a * p + b * ℓ : ℤ) : O) = 1 := by rw [hab, Int.cast_one]
  rw [← this]
  push_cast
  exact add_mem (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hℓ)

/-- **Item 1 of Deligne–Serre §6.8, over one local ring.** Let `ℓ ∈ 𝔪`, and let the values of
`ε` and `ε'` lie in `O`. If two systems `(k, ε, (a_p))` and `(k', ε', (a'_p))` have `a p = a' p`
and `ε(p) p^(k-1) ≡ ε'(p) p^(k'-1)` modulo `𝔪` for every prime `p ∤ Nℓ`, then they have the same
field `k_f`, and a representation is attached to one if and only if it is attached to the other.
The step from one local ring to two (`O ⊆ O'`) is not done here.

Source: Deligne–Serre, §6.8, p. 522. -/
theorem kf_eq_and_isAttached_iff (hℓ : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) {k k' : ℕ}
    {ε ε' : DirichletCharacter ℂ N} (hε : ∀ d, ε d ∈ O) (hε' : ∀ d, ε' d ∈ O)
    {a a' : ℕ → IsLocalRing.ResidueField O}
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → a p = a' p)
    (he : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      InMax O (ε (p : ZMod N) * (p : ℂ) ^ (k - 1) - ε' (p : ZMod N) * (p : ℂ) ^ (k' - 1))) :
    kf O N ℓ ε a = kf O N ℓ ε' a' ∧
      ∀ {F : Type*} [Field F] (ρ : GQ →* GL (Fin 2) F) (ι : F →+* IsLocalRing.ResidueField O),
        IsAttached O N ℓ k ε a ρ ι ↔ IsAttached O N ℓ k' ε' a' ρ ι := by
  -- the residues of `ε(p) p^(k-1)` and `ε'(p) p^(k'-1)` agree
  have hre : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      IsLocalRing.residue O ⟨_, mem_e (k := k) hε p⟩ =
        IsLocalRing.residue O ⟨_, mem_e (k := k') hε' p⟩ :=
    fun p hp hpN ↦ residue_eq_of_inMax (he p hp hpN)
  -- each generator of one field lies in the other
  have hgen : ∀ {k k' : ℕ} {ε ε' : DirichletCharacter ℂ N} (hε : ∀ d, ε d ∈ O)
      (hε' : ∀ d, ε' d ∈ O) {a a' : ℕ → IsLocalRing.ResidueField O},
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ → a p = a' p) →
      (∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        IsLocalRing.residue O ⟨_, mem_e (k := k) hε p⟩ =
          IsLocalRing.residue O ⟨_, mem_e (k := k') hε' p⟩) →
      kf O N ℓ ε a ≤ kf O N ℓ ε' a' := by
    intro k k' ε ε' hε hε' a a' ha hre
    refine Subfield.closure_le.mpr ?_
    rintro x ⟨p, hp, hpN, rfl | ⟨y, hy, rfl⟩⟩
    · rw [ha p hp hpN]
      exact Subfield.subset_closure ⟨p, hp, hpN, Or.inl rfl⟩
    · have hpℓ : ¬p ∣ ℓ := fun h ↦ hpN (h.mul_left N)
      have hr := residue_natCast_ne_zero hℓ hp hpℓ
      set y' : O := ⟨ε' (p : ZMod N), hε' _⟩
      have hy' : IsLocalRing.residue O y' ∈ kf O N ℓ ε' a' :=
        Subfield.subset_closure ⟨p, hp, hpN, Or.inr ⟨y', rfl, rfl⟩⟩
      have h1 : IsLocalRing.residue O ⟨_, mem_e (k := k) hε p⟩ =
          IsLocalRing.residue O y * IsLocalRing.residue O (p : O) ^ (k - 1) := by
        rw [← map_pow, ← map_mul]
        congr 1
        exact Subtype.ext (by simp [hy])
      have h2 : IsLocalRing.residue O ⟨_, mem_e (k := k') hε' p⟩ =
          IsLocalRing.residue O y' * IsLocalRing.residue O (p : O) ^ (k' - 1) := by
        rw [← map_pow, ← map_mul]
        congr 1
      have hpk : IsLocalRing.residue O (p : O) ^ (k - 1) ≠ 0 := pow_ne_zero _ hr
      have : IsLocalRing.residue O y = IsLocalRing.residue O y' *
          IsLocalRing.residue O (p : O) ^ (k' - 1) / IsLocalRing.residue O (p : O) ^ (k - 1) := by
        rw [eq_div_iff hpk, ← h1, ← h2, hre p hp hpN]
      rw [this]
      have hpmem : IsLocalRing.residue O (p : O) ∈ kf O N ℓ ε' a' := by
        rw [map_natCast]
        exact natCast_mem (kf O N ℓ ε' a') p
      exact div_mem (mul_mem hy' (pow_mem hpmem _)) (pow_mem hpmem _)
  have hkf : kf O N ℓ ε a = kf O N ℓ ε' a' :=
    le_antisymm (hgen hε hε' ha hre)
      (hgen hε' hε (fun p hp hpN ↦ (ha p hp hpN).symm) fun p hp hpN ↦ (hre p hp hpN).symm)
  refine ⟨hkf, fun ρ ι ↦ ?_⟩
  unfold IsAttached
  rw [hkf]
  refine and_congr_right' (and_congr_right' (and_congr_right' (forall_congr' fun p ↦
    forall_congr' fun hp ↦ forall_congr' fun hpN ↦ forall_congr' fun 𝔭 ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ and_congr_right' (forall_congr' fun σ ↦ forall_congr' fun _ ↦ ?_))))
  rw [ha p hp hpN]
  refine and_congr_right' ⟨fun ⟨y, hy, hdet⟩ ↦ ⟨⟨_, mem_e hε' p⟩, rfl, ?_⟩,
    fun ⟨y, hy, hdet⟩ ↦ ⟨⟨_, mem_e hε p⟩, rfl, ?_⟩⟩
  · rw [hdet, ← hre p hp hpN]
    congr 1
    exact Subtype.ext hy
  · rw [hdet, hre p hp hpN]
    congr 1
    exact Subtype.ext hy

/-- **Item 2 of Deligne–Serre §6.8.** Let `ℓ` be a prime with `ℓ ∈ 𝔪`, let `k, k' ≥ 1` with
`k ≡ k' (mod ℓ - 1)`, and let the values of `ε` lie in `O`. Then for every prime `p ∤ Nℓ`,
`ε(p) p^(k-1) ≡ ε(p) p^(k'-1)` modulo `𝔪`, by Fermat's little theorem.

Source: Deligne–Serre, §6.8, p. 522. -/
theorem inMax_e_sub_e (hℓp : ℓ.Prime) (hℓ : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) {k k' : ℕ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hkk : k ≡ k' [MOD ℓ - 1]) {ε : DirichletCharacter ℂ N}
    (hε : ∀ d, ε d ∈ O) {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N * ℓ) :
    InMax O (ε (p : ZMod N) * (p : ℂ) ^ (k - 1) - ε (p : ZMod N) * (p : ℂ) ^ (k' - 1)) := by
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hpℓ : ¬ℓ ∣ p := fun h ↦ hpN (dvd_mul_of_dvd_right
    (((Nat.prime_dvd_prime_iff_eq hℓp hp).mp h) ▸ dvd_refl p) N)
  have hx : (p : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hm : k - 1 ≡ k' - 1 [MOD ℓ - 1] := by
    have h1 : k - 1 + 1 ≡ k' - 1 + 1 [MOD ℓ - 1] := by
      rwa [Nat.sub_add_cancel hk, Nat.sub_add_cancel hk']
    exact Nat.ModEq.add_right_cancel' 1 h1
  have hpow : ∀ m : ℕ, (p : ZMod ℓ) ^ m = (p : ZMod ℓ) ^ (m % (ℓ - 1)) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m (ℓ - 1), pow_add, pow_mul,
      ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have hz : (((p : ℤ) ^ (k - 1) : ℤ) : ZMod ℓ) = (((p : ℤ) ^ (k' - 1) : ℤ) : ZMod ℓ) := by
    push_cast
    rw [hpow (k - 1), hpow (k' - 1), hm]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ ℓ).mp hz
  refine ⟨⟨ε (p : ZMod N), hε _⟩ * ((ℓ : O) * (-t : ℤ)),
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hℓ), ?_⟩
  have htC : ((p : ℂ) ^ (k' - 1) - (p : ℂ) ^ (k - 1)) = (ℓ : ℂ) * t := by
    exact_mod_cast ht
  push_cast
  linear_combination (ε (p : ZMod N)) * htC

/-- **Item 3 of Deligne–Serre §6.8, over one local ring.** Let `(k, ε, f, (a_p))` be a datum
(`IsDatum`), and let `f'` be a form of type `(k', ε')`, `k' ≥ 1`, with the values of `ε'` in `O`,
whose `q`-coefficients are congruent to those of `f` modulo `𝔪`, with
`ε(p) p^(k-1) ≡ ε'(p) p^(k'-1)` modulo `𝔪` for every prime `p ∤ Nℓ`. Then `(k', ε', f', (a_p))`
is a datum with the same eigenvalues; the integrality of `f'` is derived.

Source: Deligne–Serre, §6.8, p. 522. -/
theorem isDatum_of_congruent {k k' : ℕ} {ε ε' : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) (k : ℤ)} {f' : ModularForm (Gamma1 N) (k' : ℤ)}
    {a : ℕ → IsLocalRing.ResidueField O} (hD : IsDatum O N ℓ k ε f a) (hk' : 1 ≤ k')
    (hε' : ∀ d, ε' d ∈ O) (hf' : ModularForm.HasNebentypus ε' f')
    (hcong : ∀ n, InMax O (qCoeff f n - qCoeff f' n))
    (he : ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      InMax O (ε (p : ZMod N) * (p : ℂ) ^ (k - 1) - ε' (p : ZMod N) * (p : ℂ) ^ (k' - 1))) :
    IsDatum O N ℓ k' ε' f' a := by
  obtain ⟨-, hε, -, hint, hne, heig⟩ := hD
  obtain ⟨hne_iff, htp⟩ := congruent_forms_coeff_recurrence_transfer f f' hint hcong
  have hint' : ∀ n, qCoeff f' n ∈ O := fun n ↦ by
    obtain ⟨m, -, hm⟩ := hcong n
    have : qCoeff f' n = qCoeff f n - m := by rw [hm]; ring
    rw [this]
    exact O.sub_mem (hint n) m.2
  refine ⟨hk', hε', hf', hint', hne_iff.mp hne, fun p hp hpN n ↦ ?_⟩
  obtain ⟨â, hâ⟩ := IsLocalRing.residue_surjective (a p)
  have hf : ∀ n, InMax O (qCoeff f (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
      (if p ∣ n then qCoeff f (n / p) else 0) - â * qCoeff f n) := fun n ↦ by
    obtain ⟨y, z, hy, hz, hyz⟩ := heig p hp hpN n
    refine ⟨y - â * z, ?_, by push_cast; rw [hy, hz]; rfl⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, hyz, hâ, sub_self]
  obtain ⟨m, hm, hmeq⟩ := htp _ _ (mem_e hε p) (mem_e hε' p) (he p hp hpN) p â â.2 hf n
  refine ⟨m + â * ⟨qCoeff f' n, hint' n⟩, ⟨qCoeff f' n, hint' n⟩,
    by push_cast; rw [hmeq]; unfold heckeCoeff; ring, rfl, ?_⟩
  rw [map_add, (IsLocalRing.residue_eq_zero_iff m).mpr hm, zero_add, map_mul, hâ]

end MetaMathlibExt.DeligneSerre67
