/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerCuspForm
public import MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0

/-!
# Atkin–Lehner operators on the old and new subspaces of `S_k(Γ₀(N))`

For an Atkin–Lehner datum `W : ModularForm.AtkinLehnerDatum N Q`:

* `CuspForm.atkinLehner_mem_oldSubmoduleGamma0`: `W` maps the old subspace of `S_k(Γ₀(N))` to
  itself;
* `CuspForm.atkinLehner_mem_newSubmoduleGamma0`: `W` maps the new subspace of `S₂(Γ₀(N))` to
  itself, by adjointness.

For `g` of level `R ≠ N` with `d R ∣ N`, put `Q₁ = gcd(Q, R)`, `R' = gcd(R, N/Q)`,
`d_Q = gcd(d, Q)`, `d₀ = gcd(d, N/Q)`, so that `R = Q₁ R'`, `d = d_Q d₀`, `Q = Q₁ d_Q e` and
`N/Q = d₀ R' t`. For any datum `W'` at level `R` and exact divisor `Q₁`,
`diag(d, 1) W = d_Q · γ · W' diag(d₀ e, 1)` with an explicit `γ ∈ Γ₀(R)`, so
`(g ∣ diag(d, 1)) ∣ W = d_Q ^ (k - 2) (g ∣ W') ∣ diag(d₀ e, 1)`, which, as `R ≠ N` and
`d₀ e R ∣ N`, is again an oldform. (Without `R ≠ N` the claim fails: for `R = N` and `d = Q = 1`
the map `g ↦ g ∣ diag(d, 1)` is the identity of the whole space.) For `Q = N`
these are `CuspForm.fricke_mem_oldSubmoduleGamma0` and `CuspForm.fricke_mem_newSubmoduleGamma0`.

## References

* M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Definition 2.3 (old forms as the sum of the
  images of the level-raising maps, new forms as their Petersson orthogonal complement), for
  `Γ₁(N)`.
* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (2003), Definitions 11.1.2 and
  11.1.6, pp. 95–96 (old and new subspaces).
* C. Delaunay, *Critical and ramification points of the modular parametrization of an elliptic
  curve*, J. Théor. Nombres Bordeaux 17 (2005), 109–124: §2, pp. 112 and 114, the Atkin–Lehner
  operator `W_Q` for `Q ∣ N` with `gcd(Q, N/Q) = 1` and its matrix.

None of these references states that `W_Q` maps the old or the new subspace into itself; both
statements are derived here. No source cited here states this step.
-/

@[expose] public section

set_option autoImplicit false

open Matrix UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace CuspForm

variable {N Q : ℕ} [NeZero N]

-- The conjugating matrix `γ` of `diag(d, 1) W = d_Q · γ · W' diag(d₀ e, 1)`, for
-- `W = !![Q a, b; Q R_N, Q]`, `W' = !![Q₁ a', b'; Q₁ R', Q₁]`, `Q = Q₁ d_Q e`, `R_N = d₀ R' t`.
private def oldConj (Q₁ dQ e d₀ R' t a b a' b' : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![Q₁ * dQ * a - b * R' * d₀, -dQ * a * b' + b * a' * d₀;
    Q₁ * R' * (t - e), -R' * t * b' + Q₁ * a' * e]

-- `det γ` is the product of the two Bézout expressions.
private lemma det_oldConj (Q₁ dQ e d₀ R' t a b a' b' : ℤ) (hb' : Q₁ * a' - R' * b' = 1)
    (hb : Q₁ * dQ * e * a - d₀ * R' * t * b = 1) :
    (oldConj Q₁ dQ e d₀ R' t a b a' b').det = 1 := by
  rw [oldConj, det_fin_two_of]
  linear_combination (Q₁ * dQ * e * a - d₀ * R' * t * b) * hb' + hb

-- `W` maps the oldform `g ∣ diag(d, 1)` to an oldform.
private lemma atkinLehner_rescaleLin_mem (W : AtkinLehnerDatum N Q) {k : ℤ} {R d : ℕ}
    (h : d * R ∣ N) (hR : R ≠ N) (g : CuspForm (Gamma0 R) k) :
    atkinLehner W k (rescaleLin h k g) ∈ oldSubmoduleGamma0 N k := by
  have : NeZero R := ⟨fun h0 => NeZero.ne N (by simpa [h0] using h)⟩
  have hd0 : d ≠ 0 := fun h0 => NeZero.ne N (by simpa [h0] using h)
  have hcop : Nat.Coprime Q W.R :=
    Nat.isCoprime_iff_coprime.1 ⟨W.a, -W.b, by linear_combination W.bezout⟩
  have hdR : d * R ∣ Q * W.R := by rw [← W.hM]; exact h
  -- the factorizations
  have hRfac : R = Nat.gcd Q R * Nat.gcd R W.R := by
    have := Nat.Coprime.gcd_mul R hcop
    rwa [Nat.gcd_eq_left ((dvd_mul_left R d).trans hdR), Nat.gcd_comm R Q] at this
  have hdfac : d = Nat.gcd d Q * Nat.gcd d W.R := by
    have := Nat.Coprime.gcd_mul d hcop
    rwa [Nat.gcd_eq_left ((dvd_mul_right d R).trans hdR)] at this
  set Q₁ := Nat.gcd Q R with hQ₁def
  set R' := Nat.gcd R W.R with hR'def
  set dQ := Nat.gcd d Q with hdQdef
  set d₀ := Nat.gcd d W.R with hd₀def
  have hQ₁ : Q₁ ∣ Q := Nat.gcd_dvd_left Q R
  have hdQ : dQ ∣ Q := Nat.gcd_dvd_right d Q
  have hR' : R' ∣ W.R := Nat.gcd_dvd_right R W.R
  have hd₀ : d₀ ∣ W.R := Nat.gcd_dvd_right d W.R
  obtain ⟨e, he⟩ : Q₁ * dQ ∣ Q := by
    refine (Nat.coprime_mul_iff_left.2 ⟨hcop.coprime_dvd_left hQ₁,
      hcop.coprime_dvd_left hdQ⟩).dvd_of_dvd_mul_right
      ((mul_dvd_mul (Nat.gcd_dvd_right Q R) (Nat.gcd_dvd_left d Q)).trans ?_)
    rw [mul_comm]
    exact hdR
  obtain ⟨t, ht⟩ : d₀ * R' ∣ W.R :=
    (Nat.coprime_mul_iff_left.2 ⟨hcop.symm.coprime_dvd_left hd₀,
      hcop.symm.coprime_dvd_left hR'⟩).dvd_of_dvd_mul_left
      ((mul_dvd_mul (Nat.gcd_dvd_left d W.R) (Nat.gcd_dvd_left R W.R)).trans hdR)
  have he0 : e ≠ 0 := fun h0 => W.q_pos.ne' (by rw [he, h0, mul_zero])
  have hdQ0 : dQ ≠ 0 := fun h0 => hd0 (by rw [hdfac, h0, zero_mul])
  have hd₀0 : d₀ ≠ 0 := fun h0 => hd0 (by rw [hdfac, h0, mul_zero])
  have hQ' : (Q : ℤ) = Q₁ * dQ * e := by exact_mod_cast he
  have hWR' : (W.R : ℤ) = d₀ * R' * t := by exact_mod_cast ht
  have h' : d₀ * e * R ∣ N := ⟨dQ * t, by
    have hN := W.hM_int
    rw [hQ', hWR'] at hN
    have hR'' : (R : ℤ) = Q₁ * R' := by exact_mod_cast hRfac
    exact_mod_cast (show (N : ℤ) = d₀ * e * R * (dQ * t) by rw [hN, hR'']; ring)⟩
  -- the datum `W'` at level `R` and exact divisor `Q₁`
  obtain ⟨u, v, huv⟩ := Nat.Coprime.isCoprime
    ((hcop.coprime_dvd_left hQ₁).coprime_dvd_right hR')
  let W' : AtkinLehnerDatum R Q₁ := ⟨R', hRfac, u, -v, by linear_combination huv⟩
  have hb' : (Q₁ : ℤ) * u - R' * (-v) = 1 := by linear_combination huv
  have hbW : (Q₁ : ℤ) * dQ * e * W.a - d₀ * R' * t * W.b = 1 := by
    have := W.bezout
    rw [hQ', hWR'] at this
    exact this
  have hdet := det_oldConj Q₁ dQ e d₀ R' t W.a W.b u (-v) hb' hbW
  let γ : SL(2, ℤ) := ⟨_, hdet⟩
  have hγ : γ ∈ Gamma0 R := Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    ⟨t - e, by simp [γ, oldConj, hRfac]⟩)
  -- `diag(d, 1) W = γ W' diag(d₀ e, 1) d_Q` in `GL(2, ℝ)`
  have hGL : heckeDiagMatrix d * W.alGL = SpecialLinearGroup.mapGL ℝ γ *
      (W'.alGL * heckeDiagMatrix (d₀ * e)) *
        GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (dQ : ℝ) (Nat.cast_ne_zero.2 hdQ0)) := by
    have hQR : (Q : ℝ) = Q₁ * dQ * e := by exact_mod_cast he
    have hdR' : (d : ℝ) = dQ * d₀ := by exact_mod_cast hdfac
    have hWRR : (W.R : ℝ) = d₀ * R' * t := by exact_mod_cast ht
    have hbR : (Q₁ : ℝ) * u - R' * (-v) = 1 := by exact_mod_cast hb'
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_heckeDiagMatrix hd0,
      val_heckeDiagMatrix (mul_ne_zero hd₀0 he0), AtkinLehnerDatum.alGL_coe,
      AtkinLehnerDatum.alGL_coe, SpecialLinearGroup.mapGL_coe_matrix,
      SpecialLinearGroup.map_apply_coe,
      show ((GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (dQ : ℝ) (Nat.cast_ne_zero.2 hdQ0)) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) = Matrix.scalar (Fin 2) (dQ : ℝ) from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γ, W', oldConj, AtkinLehnerDatum.mat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.natCast_apply, hQR, hdR', hWRR]
    · linear_combination (-(dQ * d₀ * (Q₁ * dQ * e * (W.a : ℝ)))) * hbR
    · linear_combination (-(dQ * d₀ * (W.b : ℝ))) * hbR
    · linear_combination (-((Q₁ : ℝ) * dQ * e * (d₀ * R' * t))) * hbR
    · linear_combination (-((Q₁ : ℝ) * dQ * e)) * hbR
  have key : atkinLehner W k (rescaleLin h k g) =
      ((dQ : ℂ) ^ (k - 2)) • rescaleLin h' k (atkinLehner W' k g) := by
    apply DFunLike.coe_injective
    rw [FunLike.coe_smul]
    change (⇑g ∣[k] heckeDiagMatrix d) ∣[k] W.alGL =
      (dQ : ℂ) ^ (k - 2) • ((⇑g ∣[k] W'.alGL) ∣[k] heckeDiagMatrix (d₀ * e))
    rw [← SlashAction.slash_mul, hGL, SlashAction.slash_mul, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq g _ (Subgroup.mem_map_of_mem _ hγ),
      SlashAction.slash_mul, slash_scalar_natCast]
  rw [key]
  exact Submodule.smul_mem _ _ (rescaleLin_mem_oldSubmoduleGamma0 h' hR _)

-- `W` maps the old subspace of `S_k(Γ₀(N))` to itself; for `Q = N` this is
-- `CuspForm.fricke_mem_oldSubmoduleGamma0`.
theorem atkinLehner_mem_oldSubmoduleGamma0 (W : AtkinLehnerDatum N Q) {k : ℤ}
    {f : CuspForm (Gamma0 N) k} (hf : f ∈ oldSubmoduleGamma0 N k) :
    atkinLehner W k f ∈ oldSubmoduleGamma0 N k := by
  have hle : oldSubmoduleGamma0 N k ≤ (oldSubmoduleGamma0 N k).comap (atkinLehner W k) := by
    refine iSup_le fun R => iSup_le fun d => iSup_le fun h => iSup_le fun hR => ?_
    rintro _ ⟨g, rfl⟩
    exact atkinLehner_rescaleLin_mem W h hR g
  exact hle hf

-- `W` maps the new subspace of `S₂(Γ₀(N))` to itself; for `Q = N` this is
-- `CuspForm.fricke_mem_newSubmoduleGamma0`.
theorem atkinLehner_mem_newSubmoduleGamma0 (W : AtkinLehnerDatum N Q)
    {f : CuspForm (Gamma0 N) 2} (hf : f ∈ newSubmoduleGamma0 N 2) :
    atkinLehner W 2 f ∈ newSubmoduleGamma0 N 2 := fun h hh => by
  have h2 : atkinLehner W 2 (atkinLehner W 2 h) = h := by
    rw [atkinLehner_atkinLehner]
    simp
  rw [← h2, petersson_atkinLehner_atkinLehner]
  exact hf _ (atkinLehner_mem_oldSubmoduleGamma0 W hh)

end CuspForm

end
