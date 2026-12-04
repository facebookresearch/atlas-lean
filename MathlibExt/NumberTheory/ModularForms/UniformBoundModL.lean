/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Galois.FrobeniusFillsImage
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.BoundedSemisimple
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Analysis.PSeries
public import Mathlib.RepresentationTheory.Semisimple

/-!
# Uniform bound on the images of the representations modulo `ℓ`

* `MetaMathlibExt.UniformBoundModL.ChebotarevDensity`: the Chebotarev density theorem for `ℚ`, as
  an explicit hypothesis; it implies `FrobeniusFillsImage.ChebotarevFrob`.
* `MetaMathlibExt.UniformBoundModL.exists_card_range_le`: Lemmes 8.3–8.4 of Deligne–Serre, the
  uniform bound `|G_ℓ| ≤ A` on the images of the representations modulo `ℓ`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped Pointwise

namespace MetaMathlibExt.UniformBoundModL

local notation "GQ" => AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

-- The ratio `∑_{p ∈ X} p^{-s} / ∑_p p^{-s}` over the primes `p`, whose limit as `s → 1⁺` is the
-- Dirichlet density of `X` (the convention of `dirichlet_density_primes_arithmetic_progression`;
-- Deligne–Serre normalize by `log (1/(s-1))`, which is equivalent).
noncomputable def primeRatio (X : Set ℕ) (s : ℝ) : ℝ :=
  (∑' p : {p : ℕ // p.Prime ∧ p ∈ X}, ((p : ℕ) : ℝ) ^ (-s)) /
    ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ) ^ (-s)

-- `X` has upper Dirichlet density at most `η`: `limsup_{s → 1⁺} primeRatio X s ≤ η`.
def UpperDensityLE (X : Set ℕ) (η : ℝ) : Prop :=
  ∀ η' > η, ∀ᶠ s in 𝓝[>] (1 : ℝ), primeRatio X s ≤ η'

-- The primes `p ∉ S` with an arithmetic Frobenius element whose image under `φ` lies in `C`.
def frobPrimes {G : Type*} [Group G] (φ : GQ →* G) (C : Set G) (S : Finset ℕ) : Set ℕ :=
  {p | p ∉ S ∧ ∃ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal ∧
    𝔭.under ℤ = Ideal.span {(p : ℤ)} ∧ ∃ σ : GQ, IsArithFrobAt ℤ σ 𝔭 ∧ φ σ ∈ C}

/-- The Chebotarev density theorem for `ℚ`, as a proposition. For every group `G`, every
homomorphism `φ : Gal(ℚ̄/ℚ) → G` with open kernel (so that `φ(Gal(ℚ̄/ℚ))` is finite: it is the
Galois group of the finite Galois extension of `ℚ` cut out by the kernel), every subset `C ⊆ G`
stable under conjugation and every finite set `S` of natural numbers, let `X` be the set of
`p ∉ S` for which there are a maximal ideal `𝔭` of `ℤ̄` (the integral closure of `ℤ` in `ℚ̄`) with
`𝔭 ∩ ℤ = pℤ` and an arithmetic Frobenius element `σ` at `𝔭` with `φ(σ) ∈ C` (`frobPrimes φ C S`).
Then `X` has Dirichlet density `|C ∩ φ(Gal(ℚ̄/ℚ))| / |φ(Gal(ℚ̄/ℚ))|`:
`(∑_{p ∈ X} p^{-s}) / (∑_p p^{-s})`, the sums running over the primes (`primeRatio`), tends to that
ratio as `s → 1⁺`.

It is not proved here. It implies `FrobeniusFillsImage.ChebotarevFrob`
(`chebotarevFrob_of_chebotarevDensity`). Deligne–Serre use it in the proof of Lemme 8.3, p. 525. -/
def ChebotarevDensity : Prop :=
  ∀ {G : Type} [Group G] (φ : GQ →* G), IsOpen (φ.ker : Set GQ) → ∀ C : Set G,
    (∀ c ∈ C, ∀ g : G, g * c * g⁻¹ ∈ C) → ∀ S : Finset ℕ,
      Tendsto (primeRatio (frobPrimes φ C S)) (𝓝[>] 1)
        (𝓝 ((Nat.card (C ∩ Set.range φ : Set G) : ℝ) / Nat.card φ.range))

-- `∑ n^{-s}` converges for `s > 1` (`Real.summable_nat_rpow_inv`).
private theorem summable_rpow_neg {s : ℝ} (hs : 1 < s) : Summable fun n : ℕ ↦ (n : ℝ) ^ (-s) := by
  simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.2 hs

-- `primeRatio` is monotone in the set of primes.
theorem primeRatio_mono {A B : Set ℕ} (hAB : ∀ p, p.Prime → p ∈ A → p ∈ B) {s : ℝ} (hs : 1 < s) :
    primeRatio A s ≤ primeRatio B s := by
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-s) := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  refine div_le_div_of_nonneg_right ?_ (tsum_nonneg fun p ↦ hnn p)
  change (∑' p : ({p : ℕ | p.Prime ∧ p ∈ A} : Set ℕ), ((p : ℕ) : ℝ) ^ (-s)) ≤
    ∑' p : ({p : ℕ | p.Prime ∧ p ∈ B} : Set ℕ), ((p : ℕ) : ℝ) ^ (-s)
  rw [tsum_subtype {p : ℕ | p.Prime ∧ p ∈ A} (fun n : ℕ ↦ (n : ℝ) ^ (-s)),
    tsum_subtype {p : ℕ | p.Prime ∧ p ∈ B} (fun n : ℕ ↦ (n : ℝ) ^ (-s))]
  exact Summable.tsum_le_tsum (fun n ↦ Set.indicator_le_indicator_of_subset
    (show {p : ℕ | p.Prime ∧ p ∈ A} ⊆ {p | p.Prime ∧ p ∈ B} from fun p hp ↦ ⟨hp.1, hAB p hp.1 hp.2⟩)
    hnn n) ((summable_rpow_neg hs).indicator _)
    ((summable_rpow_neg hs).indicator _)

-- Chebotarev's density theorem implies the form `ChebotarevFrob` used for Théorème 6.7.
theorem chebotarevFrob_of_chebotarevDensity (h : ChebotarevDensity) :
    FrobeniusFillsImage.ChebotarevFrob := by
  intro U hU hUn S g
  set φ := QuotientGroup.mk' U
  have hker : φ.ker = U := QuotientGroup.ker_mk' U
  have := Subgroup.quotient_finite_of_isOpen U hU
  set C : Set (GQ ⧸ U) := {x | ∃ y, x = y * φ g * y⁻¹}
  have hC : ∀ c ∈ C, ∀ y, y * c * y⁻¹ ∈ C := by
    rintro c ⟨z, rfl⟩ y
    exact ⟨y * z, by group⟩
  have hlim := h φ (by rw [hker]; exact hU) C hC S
  -- the density is positive
  have hpos : 0 < (Nat.card (C ∩ Set.range φ : Set _) : ℝ) / Nat.card φ.range := by
    have h1 : (C ∩ Set.range φ : Set _).Nonempty := ⟨φ g, ⟨1, by group⟩, g, rfl⟩
    have : Finite (C ∩ Set.range φ : Set _) := Subtype.finite
    have : Finite φ.range := Subtype.finite
    have : Nonempty ↥(C ∩ Set.range φ) := h1.to_subtype
    exact div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)
  -- so the set of such primes is nonempty
  obtain ⟨⟨p, hp, hpS, 𝔭, h𝔭, hp𝔭, σ, hσ, y, hy⟩⟩ :
      Nonempty {p : ℕ // p.Prime ∧ p ∈ frobPrimes φ C S} := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have h0 : primeRatio (frobPrimes φ C S) = fun _ ↦ 0 := by
      funext s
      have := hcon
      simp only [primeRatio, tsum_empty, zero_div]
    rw [h0] at hlim
    exact hpos.ne' (tendsto_nhds_unique hlim tendsto_const_nhds)
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk'_surjective U y
  rw [show QuotientGroup.mk' U τ = φ τ from rfl] at hy
  refine ⟨p, hp, hpS, τ⁻¹ • 𝔭, ?_, by rw [Ideal.under_smul, hp𝔭], τ⁻¹ * σ * τ⁻¹⁻¹,
    hσ.conj τ⁻¹, ?_⟩
  · rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
  · rw [← hker, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, hy]
    group

open Polynomial in
-- `1 - a T + e T²`.
noncomputable def frobPoly {R : Type*} [CommRing R] (a e : R) : R[X] :=
  1 - C a * X + C e * X ^ 2

-- `det(1 - gT)` is invariant under conjugation.
theorem charpolyRev_conj {K : Type*} [Field K] (h g : GL (Fin 2) K) :
    ((h * g * h⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).charpolyRev =
      (g : Matrix (Fin 2) (Fin 2) K).charpolyRev := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Units.val_mul, Units.val_mul,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

-- Lemme 8.3: for every `η > 0` there is `M` such that every `G_ℓ` satisfies `C(η, M)`.
theorem satisfiesFewCharpolys_of_chebotarev (hCheb : ChebotarevDensity) {N : ℕ} [NeZero N]
    {R : Type*} [CommRing R] (a e : ℕ → R) (he : (Set.range e).Finite)
    (hX : ∀ η > 0, ∃ X : Set ℕ, UpperDensityLE X η ∧
      ∃ Y : Finset R, ∀ p : ℕ, p.Prime → ¬p ∣ N → p ∉ X → a p ∈ Y) :
    ∀ η > 0, ∃ M : ℕ, ∀ (L : Set ℕ), (∀ ℓ ∈ L, ℓ.Prime) →
      ∀ (ρ : ∀ ℓ : ℕ, GQ →* GL (Fin 2) (ZMod ℓ)) (r : ∀ ℓ ∈ L, R →+* ZMod ℓ),
      (∀ ℓ ∈ L, IsOpen ((ρ ℓ).ker : Set GQ)) →
      (∀ ℓ (hℓ : ℓ ∈ L), ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
              (frobPoly (a p) (e p)).map (r ℓ hℓ)) →
      ∀ ℓ ∈ L, Matrix.GeneralLinearGroup.SatisfiesFewCharpolys η M (ρ ℓ).range := by
  classical
  intro η hη
  obtain ⟨X, hXd, Y, hY⟩ := hX η hη
  set 𝓜 : Finset (Polynomial R) := (Y ×ˢ he.toFinset).image fun yz ↦ frobPoly yz.1 yz.2
  refine ⟨𝓜.card, fun L hL ρ r hopen hfrob ℓ hℓ ↦ ?_⟩
  have hℓp := hL ℓ hℓ
  have : Fact ℓ.Prime := ⟨hℓp⟩
  set G := (ρ ℓ).range
  set Mℓ := 𝓜.image (Polynomial.map (r ℓ hℓ))
  set C : Set (GL (Fin 2) (ZMod ℓ)) :=
    {g | (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev ∉ Mℓ}
  have hC : ∀ c ∈ C, ∀ g, g * c * g⁻¹ ∈ C := fun c hc g ↦ by
    simp only [C, Set.mem_ofPred_eq, charpolyRev_conj] at hc ⊢
    exact hc
  have hlim := hCheb (ρ ℓ) (hopen ℓ hℓ) C hC (N * ℓ).primeFactors
  -- the density `|C ∩ G| / |G|` is at most `η`
  have hdens : (Nat.card ↥(C ∩ Set.range (ρ ℓ)) : ℝ) / Nat.card G ≤ η := by
    refine le_of_forall_gt_imp_ge_of_dense fun η' hη' ↦ le_of_tendsto hlim ?_
    filter_upwards [hXd η' hη', self_mem_nhdsWithin] with s hs hs1
    refine le_trans (primeRatio_mono (fun p hp hpP ↦ ?_) hs1) hs
    obtain ⟨hpS, 𝔭, h𝔭, hp𝔭, σ, hσ, hσC⟩ := hpP
    have hpN : ¬p ∣ N * ℓ := fun hd ↦ hpS (Nat.mem_primeFactors.2
      ⟨hp, hd, mul_ne_zero (NeZero.ne N) hℓp.ne_zero⟩)
    by_contra hpX
    apply hσC
    rw [hfrob ℓ hℓ p hp hpN 𝔭 h𝔭 hp𝔭 σ hσ]
    refine Finset.mem_image.2 ⟨frobPoly (a p) (e p), Finset.mem_image.2
      ⟨(a p, e p), Finset.mem_product.2 ⟨hY p hp (fun h ↦ hpN (h.mul_right ℓ)) hpX,
        he.mem_toFinset.2 ⟨p, rfl⟩⟩, rfl⟩, rfl⟩
  -- `H`: the elements of `G` with `det(1 - gT)` in the reduction of `𝓜`
  set GF := Finset.univ.filter fun g : GL (Fin 2) (ZMod ℓ) ↦ g ∈ G
  set H := GF.filter fun g : GL (Fin 2) (ZMod ℓ) ↦
    (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev ∈ Mℓ
  have hG : Nat.card G = GF.card := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hCG : Nat.card ↥(C ∩ Set.range (ρ ℓ)) = (GF.filter fun g : GL (Fin 2) (ZMod ℓ) ↦
      ¬(g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev ∈ Mℓ).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    ext g
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_ofPred_eq, G, MonoidHom.mem_range, Set.mem_range]
    tauto
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := GF) (fun g : GL (Fin 2) (ZMod ℓ) ↦ (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev ∈ Mℓ)
  have hGpos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  refine ⟨H, fun h hh ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hh).1).2, ?_, ?_⟩
  · rw [hCG, div_le_iff₀ hGpos] at hdens
    rw [hG] at hdens ⊢
    have : (H.card : ℝ) + (GF.filter fun g : GL (Fin 2) (ZMod ℓ) ↦
        ¬(g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev ∈ Mℓ).card = GF.card := by
      exact_mod_cast hsplit
    linarith
  · refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := Mℓ) fun x hx ↦ ?_))
      (Nat.cast_le.2 (Finset.card_image_le (s := 𝓜) (f := Polynomial.map (r ℓ hℓ))))
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hh).2

-- The image of a semisimple representation `G → GL₂(K)` is a semisimple subgroup: every stable
-- line has a stable complement.
theorem semisimple_range {K : Type*} [Field K] {G : Type*} [Group G] (ρ : G →* GL (Fin 2) K)
    (hss : IsSemisimpleModule (MonoidAlgebra K G)
      (Representation.asModule ((Matrix.GeneralLinearGroup.stdRep (Fin 2) K).comp ρ)))
    (L : Submodule K (Fin 2 → K))
    (hL : ∀ g ∈ ρ.range, ∀ v ∈ L, (g : Matrix (Fin 2) (Fin 2) K).mulVec v ∈ L) :
    ∃ L' : Submodule K (Fin 2 → K), IsCompl L L' ∧
      ∀ g ∈ ρ.range, ∀ v ∈ L', (g : Matrix (Fin 2) (Fin 2) K).mulVec v ∈ L' := by
  set σ := (Matrix.GeneralLinearGroup.stdRep (Fin 2) K).comp ρ
  have hR := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).2 hss
  let S : Subrepresentation σ := ⟨L, fun s v hv ↦ hL _ ⟨s, rfl⟩ v hv⟩
  obtain ⟨T, hST⟩ := ComplementedLattice.exists_isCompl S
  refine ⟨T.toSubmodule, ⟨?_, ?_⟩, ?_⟩
  · rw [disjoint_iff]
    have h := congrArg Subrepresentation.toSubmodule hST.inf_eq_bot
    rwa [Subrepresentation.toSubmodule_inf] at h
  · rw [codisjoint_iff]
    have h := congrArg Subrepresentation.toSubmodule hST.sup_eq_top
    rwa [Subrepresentation.toSubmodule_sup] at h
  · rintro g ⟨s, rfl⟩ v hv
    exact T.apply_mem_toSubmodule s hv

-- Lemme 8.4 with `A` independent of the family: it depends only on the data `a`, `e` and `X_η`.
theorem exists_card_range_le_uniform (hCheb : ChebotarevDensity) {N : ℕ} [NeZero N]
    {R : Type*} [CommRing R] (a e : ℕ → R) (he : (Set.range e).Finite)
    (hX : ∀ η > 0, ∃ X : Set ℕ, UpperDensityLE X η ∧
      ∃ Y : Finset R, ∀ p : ℕ, p.Prime → ¬p ∣ N → p ∉ X → a p ∈ Y) :
    ∃ A : ℝ, ∀ (L : Set ℕ), (∀ ℓ ∈ L, ℓ.Prime) →
      ∀ (ρ : ∀ ℓ : ℕ, GQ →* GL (Fin 2) (ZMod ℓ)) (r : ∀ ℓ ∈ L, R →+* ZMod ℓ),
      (∀ ℓ ∈ L, IsSemisimpleModule (MonoidAlgebra (ZMod ℓ) GQ)
        (Representation.asModule ((Matrix.GeneralLinearGroup.stdRep (Fin 2) (ZMod ℓ)).comp
          (ρ ℓ)))) →
      (∀ ℓ ∈ L, IsOpen ((ρ ℓ).ker : Set GQ)) →
      (∀ ℓ (hℓ : ℓ ∈ L), ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
        ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
          𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
            (ρ ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
              (frobPoly (a p) (e p)).map (r ℓ hℓ)) →
      ∀ ℓ ∈ L, (Nat.card (ρ ℓ).range : ℝ) ≤ A := by
  obtain ⟨M, hM⟩ := satisfiesFewCharpolys_of_chebotarev hCheb a e he hX (1 / 4) (by norm_num)
  obtain ⟨A, hA⟩ := Matrix.GeneralLinearGroup.exists_card_le_of_satisfiesFewCharpolys (1 / 4) M
    (by norm_num)
  refine ⟨A, fun L hL ρ r hss hopen hfrob ℓ hℓ ↦ ?_⟩
  have : Fact ℓ.Prime := ⟨hL ℓ hℓ⟩
  exact hA ℓ (ρ ℓ).range (fun L' _ hL' ↦ semisimple_range (ρ ℓ) (hss ℓ hℓ) L' hL')
    (hM L hL ρ r hopen hfrob ℓ hℓ)

/-- **Uniform bound on the images of the representations modulo `ℓ`** (Lemmes 8.3–8.4 of
Deligne–Serre). Let `N ≥ 1`, let `a_p, e_p` be elements of a commutative ring `R` (the eigenvalues
of a weight-one cuspidal eigenform and the values `ε(p)` of its character, in the ring of integers
of a number field `K`), with finitely many values `e_p`. Let `L` be a set of primes and, for each
`ℓ ∈ L`, `r_ℓ : R → 𝔽_ℓ` a ring map (reduction modulo a place `λ_ℓ` of `K` above `ℓ` of degree
`1`) and `ρ_ℓ : Gal(ℚ̄/ℚ) → GL₂(𝔽_ℓ)` a semisimple representation with open kernel such that
`det(1 - ρ_ℓ(σ)T) = r_ℓ(1 - a_p T + e_p T²)` for every arithmetic Frobenius element `σ` at a prime
`p ∤ Nℓ`. Assume:
* the Chebotarev density theorem, in the form `ChebotarevDensity`;
* the finiteness of the eigenvalues outside sparse sets (Deligne–Serre, Proposition 5.5,
  pp. 519–520, deduced there from Rankin's bound (5.1.1), p. 518): for every `η > 0` there are a
  set `X_η` of primes of upper density at most `η` and a finite set containing `a_p` for every
  prime `p ∤ N`, `p ∉ X_η`.

Then there is a constant `A` with `|G_ℓ| ≤ A` for every `ℓ ∈ L`, where `G_ℓ = ρ_ℓ(Gal(ℚ̄/ℚ))`.

Lemme 8.3 (`satisfiesFewCharpolys_of_chebotarev`): by Chebotarev, all but a proportion `η` of
`G_ℓ` has `det(1 - gT)` among the reductions of the finitely many `1 - a_p T + e_p T²`, `p ∉ X_η`,
so `G_ℓ` satisfies the condition `C(η, M)`. Lemme 8.4: `G_ℓ` is a semisimple subgroup
(`semisimple_range`), and Proposition 7.2
(`Matrix.GeneralLinearGroup.exists_card_le_of_satisfiesFewCharpolys`) with `η = 1/4` bounds it.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Lemmes 8.3 and 8.4, p. 525. -/
theorem exists_card_range_le (hCheb : ChebotarevDensity) {N : ℕ} [NeZero N]
    {R : Type*} [CommRing R] (a e : ℕ → R) (he : (Set.range e).Finite)
    (hX : ∀ η > 0, ∃ X : Set ℕ, UpperDensityLE X η ∧
      ∃ Y : Finset R, ∀ p : ℕ, p.Prime → ¬p ∣ N → p ∉ X → a p ∈ Y)
    (L : Set ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime) (ρ : ∀ ℓ : ℕ, GQ →* GL (Fin 2) (ZMod ℓ))
    (r : ∀ ℓ ∈ L, R →+* ZMod ℓ)
    (hss : ∀ ℓ ∈ L, IsSemisimpleModule (MonoidAlgebra (ZMod ℓ) GQ)
      (Representation.asModule ((Matrix.GeneralLinearGroup.stdRep (Fin 2) (ZMod ℓ)).comp (ρ ℓ))))
    (hopen : ∀ ℓ ∈ L, IsOpen ((ρ ℓ).ker : Set GQ))
    (hfrob : ∀ ℓ (hℓ : ℓ ∈ L), ∀ p : ℕ, p.Prime → ¬p ∣ N * ℓ →
      ∀ 𝔭 : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)), 𝔭.IsMaximal →
        𝔭.under ℤ = Ideal.span {(p : ℤ)} → ∀ σ : GQ, IsArithFrobAt ℤ σ 𝔭 →
          (ρ ℓ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
            (frobPoly (a p) (e p)).map (r ℓ hℓ)) :
    ∃ A : ℝ, ∀ ℓ ∈ L, (Nat.card (ρ ℓ).range : ℝ) ≤ A := by
  obtain ⟨A, hA⟩ := exists_card_range_le_uniform hCheb a e he hX
  exact ⟨A, hA L hL ρ r hss hopen hfrob⟩

end MetaMathlibExt.UniformBoundModL
