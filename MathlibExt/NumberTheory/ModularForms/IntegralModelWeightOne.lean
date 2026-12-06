/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.NebentypusHeckeEigenvalueIntegral
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# An integral model of a Hecke eigenform of weight one, with its Galois conjugates

Under the integral structure `ModularForm.HasIntegralStructureGamma1 N k`, with `k ≥ 1`, a nonzero
modular form `f` of type `(k, ε)` which is an eigenform of the Hecke operators `T_p`, `p ∤ N`, with
eigenvalues `a(p)`, has the same eigenvalues as a nonzero eigenform `g` of type `(k, ε)` whose
coefficients `σ(b(n))`, together with the `a(p)` and the values of `ε`, are images of integers of
one number field `K` under an embedding `σ : K → ℂ`; and for every embedding `τ : K → ℂ` the form
`g_τ` with coefficients `τ(b(n))` is a nonzero eigenform of type `(k, τ ∘ ε)` with eigenvalues
`τ(a(p))`. Both are cusp forms if `f` is one.

* `MetaMathlibExt.IntegralModelWeightOne.exists_integral_eigenform`: weight `k ≥ 1`.
* `MetaMathlibExt.IntegralModelWeightOne.integralModelWeightOne_of_hasIntegralStructure`: weight
  `1`.
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass NumberField

namespace MetaMathlibExt.IntegralModelWeightOne

open MetaMathlibExt.DeligneSerre67

variable {N : ℕ}

-- A `K`-linear map `ℂ → K` pulls out factors from `K` (the multiplication spelling of
-- `LinearMap.map_smul`, used by `simp` below).
private theorem map_coe_mul {K : IntermediateField ℚ ℂ} (lam : ℂ →ₗ[K] K) (r : K) (x : ℂ) :
    lam ((r : ℂ) * x) = r * lam x := by
  rw [show (r : ℂ) * x = r • x from rfl, map_smul, smul_eq_mul]

-- Transport of the eigen relation along `ρ ∘ λ`, for a `K`-linear `λ : ℂ → K` and a ring
-- homomorphism `ρ : K → ℂ`, when the eigenvalues and the values of `ε` lie in `K`.
theorem eigen_transport {K : IntermediateField ℚ ℂ} (ρ : K →+* ℂ) (lam : ℂ →ₗ[K] K) {k : ℕ}
    (hk : 1 ≤ k) {ε : DirichletCharacter ℂ N} (εK : MulChar (ZMod N) K)
    (hεK : ∀ d, ((εK d : K) : ℂ) = ε d) {a : ℕ → ℂ} (aK : ℕ → K)
    {f g : ModularForm (Gamma1 N) (k : ℤ)} (hg1 : ∀ n, qCoeff g n = ρ (lam (qCoeff f n)))
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → (aK p : ℂ) = a p ∧ ∀ n, qCoeff f (p * n) +
      ε (p : ZMod N) * (p : ℂ) ^ ((k : ℤ) - 1) * (if p ∣ n then qCoeff f (n / p) else 0) =
        a p * qCoeff f n) :
    ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff g (p * n) + εK.ringHomComp ρ (p : ZMod N) *
      (p : ℂ) ^ ((k : ℤ) - 1) * (if p ∣ n then qCoeff g (n / p) else 0) =
        ρ (aK p) * qCoeff g n := by
  intro p hp hpN n
  obtain ⟨haK, ha'⟩ := ha p hp hpN
  have hpow : (p : ℂ) ^ ((k : ℤ) - 1) = (p : ℂ) ^ (k - 1) := by
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have e1 : ε (p : ZMod N) * (p : ℂ) ^ ((k : ℤ) - 1) =
      ((εK (p : ZMod N) * (p : K) ^ (k - 1) : K) : ℂ) := by
    rw [hpow, ← hεK]; push_cast; rfl
  have h := ha' n
  rw [e1, ← haK] at h
  simp only [hg1, MulChar.ringHomComp_apply, hpow]
  split_ifs at h ⊢ with hpn
  · have := congrArg (fun z => ρ (lam z)) h
    simp only [map_add, map_coe_mul, map_mul, map_pow, map_natCast] at this
    linear_combination this
  · have := congrArg (fun z => ρ (lam z)) h
    simp only [mul_zero, add_zero, map_coe_mul, map_mul] at this
    simpa using this

-- An integral model of a Hecke eigenform of type `(k, ε)`, `k ≥ 1`, with its Galois conjugates:
-- the statement of `integralModelWeightOne_of_hasIntegralStructure` in weight `k`. The `a(p)` and
-- `ε(d)` lie in a number field `K` (`exists_numberField_eigenvalues`); write `f = ∑ cᵢ lᵢ` with
-- integral `lᵢ`, choose a `K`-linear `λ : ℂ → K`, nonzero on a coefficient of `f` and, after an
-- integer multiple, with the `λ(cᵢ)` integral; then `g = ∑ λ(cᵢ) lᵢ` and `g_τ = ∑ τ(λ(cᵢ)) lᵢ`.
theorem exists_integral_eigenform [NeZero N] {k : ℕ} (hk : 1 ≤ k)
    (h : ModularForm.HasIntegralStructureGamma1 N k) {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) (k : ℤ)} (hf0 : f ≠ 0) (hf : ModularForm.HasNebentypus ε f)
    {a : ℕ → ℂ}
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (p : ℂ) ^ ((k : ℤ) - 1) * (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σK : K →+* ℂ)
      (a' : ℕ → 𝓞 K) (e' : ZMod N → 𝓞 K) (b : ℕ → 𝓞 K) (g : ModularForm (Gamma1 N) (k : ℤ)),
      (∀ p : ℕ, p.Prime → ¬p ∣ N → σK (a' p) = a p) ∧ (∀ d, σK (e' d) = ε d) ∧
      g ≠ 0 ∧ ModularForm.HasNebentypus ε g ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff g (p * n) + ε (p : ZMod N) *
        (p : ℂ) ^ ((k : ℤ) - 1) * (if p ∣ n then qCoeff g (n / p) else 0) = a p * qCoeff g n) ∧
      (∀ n, σK (b n) = qCoeff g n) ∧
      ((∃ h : CuspForm (Gamma1 N) k, ⇑h = ⇑f) → ∃ h : CuspForm (Gamma1 N) k, ⇑h = ⇑g) ∧
      ∀ τ : K →+* ℂ, ∃ (ετ : DirichletCharacter ℂ N) (gτ : ModularForm (Gamma1 N) (k : ℤ)),
        (∀ d, ετ d = τ (e' d)) ∧ (∀ n, qCoeff gτ n = τ (b n)) ∧ gτ ≠ 0 ∧
        ModularForm.HasNebentypus ετ gτ ∧
        ((∃ h : CuspForm (Gamma1 N) k, ⇑h = ⇑f) → ∃ h : CuspForm (Gamma1 N) k, ⇑h = ⇑gτ) ∧
        ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff gτ (p * n) + ετ (p : ZMod N) *
          (p : ℂ) ^ ((k : ℤ) - 1) * (if p ∣ n then qCoeff gτ (n / p) else 0) =
            τ (a' p) * qCoeff gτ n := by
  obtain ⟨K, hfin, haK, hεK⟩ := exists_numberField_eigenvalues hk h hf0 hf ha
  have : NumberField K := NumberField.mk
  obtain ⟨m, c, hc⟩ := exists_coeffTransport h f
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, qCoeff f n₀ ≠ 0 := by
    by_contra! hcon
    exact hf0 (ModularFormClass.eq_of_forall_qCoeff_eq (one_mem_strictPeriods_Gamma1 N)
      fun n => by rw [hcon n, qCoeff_zero])
  obtain ⟨lam₀, hlam₀⟩ : ∃ φ : Module.Dual K ℂ, φ (qCoeff f n₀) ≠ 0 := by
    by_contra! hcon
    exact hn₀ ((Module.forall_dual_apply_eq_zero_iff K _).mp hcon)
  -- an integer `Y ≠ 0` making all `Y λ₀(cᵢ)` integral
  have halg : ∀ i, IsAlgebraic ℤ ((lam₀ (c i) : K) : ℂ) := fun i =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
      ((IsIntegral.of_finite ℚ (lam₀ (c i))).map K.val).isAlgebraic
  choose y hy0 hyint using fun i => (halg i).exists_integral_multiple
  have hI : ∀ z : ℤ, IsIntegral ℤ (z : ℂ) := fun z => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := z)
  set Y : ℤ := ∏ i, y i
  have hY : (Y : K) ≠ 0 := Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hy0 i)
  have hYint : ∀ i, IsIntegral ℤ ((Y : ℂ) * ((lam₀ (c i) : K) : ℂ)) := fun i => by
    rw [show (Y : ℂ) * ((lam₀ (c i) : K) : ℂ) =
        ((∏ j ∈ Finset.univ.erase i, y j : ℤ) : ℂ) * (y i • ((lam₀ (c i) : K) : ℂ)) by
      rw [zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, mul_comm (∏ j ∈ _, y j),
        Finset.mul_prod_erase _ _ (Finset.mem_univ i)]]
    exact (hI _).mul (hyint i)
  let lam : ℂ →ₗ[K] K := (Y : K) • lam₀
  have hlam : ∀ x, ((lam x : K) : ℂ) = (Y : ℂ) * ((lam₀ x : K) : ℂ) := fun x => by
    simp [lam]
  -- the character and the eigenvalues in `𝓞 K`
  let εK : MulChar (ZMod N) K :=
    { toFun := fun d => ⟨ε d, hεK d⟩
      map_one' := Subtype.ext (map_one ε)
      map_mul' := fun x y => Subtype.ext (map_mul ε x y)
      map_nonunit' := fun x hx => Subtype.ext (MulChar.map_nonunit ε hx) }
  let a' : ℕ → 𝓞 K := fun p => if hp : p.Prime ∧ ¬p ∣ N then
    ⟨⟨a p, (haK p hp.1 hp.2).1⟩, (isIntegral_algHom_iff (K.val : K →+* ℂ).toIntAlgHom
      Subtype.val_injective).mp (haK p hp.1 hp.2).2⟩ else 0
  have ha' : ∀ p, p.Prime → ¬p ∣ N → (((a' p : K)) : ℂ) = a p := fun p hp hpN => by
    simp [a', hp, hpN]
    rfl
  let e' : ZMod N → 𝓞 K := fun d => ⟨εK d, (isIntegral_algHom_iff (K.val : K →+* ℂ).toIntAlgHom
    Subtype.val_injective).mp (isIntegral_dirichletCharacter ε d)⟩
  -- transport along `ρ ∘ λ` for an embedding `ρ`
  have key : ∀ ρ : K →+* ℂ, ∃ g : ModularForm (Gamma1 N) (k : ℤ),
      (∀ n, qCoeff g n = ρ (lam (qCoeff f n))) ∧
      (∀ n, qCoeff g n ∈ AddSubgroup.closure (Set.range fun i => ρ (lam (c i)))) ∧ g ≠ 0 ∧
      ModularForm.HasNebentypus (εK.ringHomComp ρ) g ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff g (p * n) + εK.ringHomComp ρ (p : ZMod N) *
        (p : ℂ) ^ ((k : ℤ) - 1) * (if p ∣ n then qCoeff g (n / p) else 0) =
          ρ (a' p) * qCoeff g n) ∧
      ((∃ h : CuspForm (Gamma1 N) k, ⇑h = ⇑f) → ∃ h : CuspForm (Gamma1 N) k, ⇑h = ⇑g) := by
    intro ρ
    obtain ⟨g, hg, hgc, hcusp⟩ := hc (ρ.toAddMonoidHom.comp lam.toAddMonoidHom)
    have hg1 : ∀ n, qCoeff g n = ρ (lam (qCoeff f n)) := fun n => by
      have := hg 1 (one_mem _) n
      rwa [qCoeff_slash_one, qCoeff_slash_one] at this
    refine ⟨g, hg1, hgc, fun hg0 => ?_, hasNebentypus_of_coeff _ (fun d x => ?_) hg hf,
      eigen_transport ρ lam hk εK (fun d => rfl) (fun p => (a' p : K)) hg1
        fun p hp hpN => ⟨ha' p hp hpN, ha p hp hpN⟩, hcusp⟩
    · have h0 := hg1 n₀
      rw [hg0, qCoeff_zero, eq_comm, map_eq_zero_iff ρ ρ.injective] at h0
      exact hlam₀ ((smul_eq_zero.mp h0).resolve_left hY)
    · change ρ (lam (((εK d : K) : ℂ) * x)) = ρ (εK d) * ρ (lam x)
      rw [map_coe_mul, map_mul]
  obtain ⟨g, hg1, hgc, hg0, hgty, hgeig, hgcusp⟩ := key (K.val : K →+* ℂ)
  have hεval : εK.ringHomComp (K.val : K →+* ℂ) = ε := MulChar.ext fun u => rfl
  have hbex : ∀ n, ∃ x : 𝓞 K, ((x : K) : ℂ) = qCoeff g n := fun n => by
    have hy : qCoeff g n ∈ K := by
      have hle : AddSubgroup.closure (Set.range fun i => (K.val : K →+* ℂ) (lam (c i))) ≤
          K.toSubalgebra.toSubring.toAddSubgroup :=
        (AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact (lam (c i)).2)
      exact hle (hgc n)
    have hint : IsIntegral ℤ (qCoeff g n) := by
      have hle : AddSubgroup.closure (Set.range fun i => (K.val : K →+* ℂ) (lam (c i))) ≤
          (integralClosure ℤ ℂ).toSubring.toAddSubgroup :=
        (AddSubgroup.closure_le _).mpr (by
          rintro _ ⟨i, rfl⟩
          change IsIntegral ℤ ((lam (c i) : K) : ℂ)
          rw [hlam]
          exact hYint i)
      exact hle (hgc n)
    exact ⟨⟨⟨_, hy⟩, (isIntegral_algHom_iff (K.val : K →+* ℂ).toIntAlgHom
      Subtype.val_injective).mp hint⟩, rfl⟩
  choose b hb using hbex
  refine ⟨K, inferInstance, inferInstance, K.val, a', e', b, g, ha', fun d => rfl, hg0,
    hεval ▸ hgty, fun p hp hpN n => ?_, hb, hgcusp, fun τ => ?_⟩
  · have := hgeig p hp hpN n
    rwa [hεval, show (K.val : K →+* ℂ) (a' p : K) = a p from ha' p hp hpN] at this
  · obtain ⟨gτ, hgτ1, -, hgτ0, hgτty, hgτeig, hgτcusp⟩ := key τ
    refine ⟨εK.ringHomComp τ, gτ, fun d => rfl, fun n => ?_, hgτ0, hgτty, hgτcusp, hgτeig⟩
    rw [hgτ1 n]
    congr 1
    exact Subtype.ext ((hg1 n).symm.trans (hb n).symm)

/-- **An integral model of a Hecke eigenform of weight one, with its Galois conjugates.** Assume
the integral structure `ModularForm.HasIntegralStructureGamma1 N 1`. Let $f \ne 0$ be a modular
form of type $(1, \varepsilon)$ on $\Gamma_0(N)$ which is an eigenform of the Hecke operators
$T_p$, $p \nmid N$, with eigenvalues $a(p)$, in the form of its $q$-coefficients
$a_{pn} + \varepsilon(p)\,a_{n/p} = a(p)\,a_n$. Then there are a number field $K$ with an
embedding $\sigma : K \to \mathbb{C}$, integers $a'(p)$ and $\varepsilon'(d)$ of $K$ with
$\sigma(a'(p)) = a(p)$ and $\sigma(\varepsilon'(d)) = \varepsilon(d)$, integers $b(n)$ of $K$, and
a nonzero modular form $g$ of type $(1, \varepsilon)$, with the same eigenvalues $a(p)$, whose
$q$-coefficients are $\sigma(b(n))$; and for every embedding $\tau : K \to \mathbb{C}$ there is a
nonzero eigenform $g_\tau$ of type $(1, \tau \circ \varepsilon')$ with eigenvalues $\tau(a'(p))$
and $q$-coefficients $\tau(b(n))$, the conjugate of $g$ by $\tau$. The forms
$g$ and $g_\tau$ are cusp forms if $f$ is one. A nonzero multiple of $f$ itself need not have
integral coefficients: $f$ may be $h(z) + \pi\,h(dz)$ for a newform $h$.

This is the weight-one case of `exists_integral_eigenform`: the $a(p)$ and $\varepsilon(d)$ lie in
a number field $K$, and if $f = \sum c_i \ell_i$ with integral $\ell_i$, then
$g = \sum \lambda(c_i)\ell_i$ and $g_\tau = \sum \tau(\lambda(c_i))\ell_i$ for a suitable
$K$-linear $\lambda : \mathbb{C} \to K$.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 2.7, (2.7.2)–(2.7.4), and its proof, p. 512. -/
theorem integralModelWeightOne_of_hasIntegralStructure [NeZero N]
    (h : ModularForm.HasIntegralStructureGamma1 N 1) {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) 1} (hf0 : f ≠ 0) (hf : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σK : K →+* ℂ)
      (a' : ℕ → 𝓞 K) (e' : ZMod N → 𝓞 K) (b : ℕ → 𝓞 K) (g : ModularForm (Gamma1 N) 1),
      (∀ p : ℕ, p.Prime → ¬p ∣ N → σK (a' p) = a p) ∧ (∀ d, σK (e' d) = ε d) ∧
      g ≠ 0 ∧ ModularForm.HasNebentypus ε g ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff g (p * n) + ε (p : ZMod N) *
        (if p ∣ n then qCoeff g (n / p) else 0) = a p * qCoeff g n) ∧
      (∀ n, σK (b n) = qCoeff g n) ∧
      ((∃ h : CuspForm (Gamma1 N) 1, ⇑h = ⇑f) → ∃ h : CuspForm (Gamma1 N) 1, ⇑h = ⇑g) ∧
      ∀ τ : K →+* ℂ, ∃ (ετ : DirichletCharacter ℂ N) (gτ : ModularForm (Gamma1 N) 1),
        (∀ d, ετ d = τ (e' d)) ∧ (∀ n, qCoeff gτ n = τ (b n)) ∧ gτ ≠ 0 ∧
        ModularForm.HasNebentypus ετ gτ ∧
        ((∃ h : CuspForm (Gamma1 N) 1, ⇑h = ⇑f) → ∃ h : CuspForm (Gamma1 N) 1, ⇑h = ⇑gτ) ∧
        ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff gτ (p * n) + ετ (p : ZMod N) *
          (if p ∣ n then qCoeff gτ (n / p) else 0) = τ (a' p) * qCoeff gτ n := by
  have hp1 : ∀ p : ℕ, (p : ℂ) ^ (((1 : ℕ) : ℤ) - 1) = 1 := fun p => by simp
  obtain ⟨K, iK, nK, σK, a', e', b, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_integral_eigenform (k := 1) le_rfl h hf0 hf (a := a) fun p hp hpN n => by
      rw [hp1, mul_one]; exact ha p hp hpN n
  refine ⟨K, iK, nK, σK, a', e', b, g, h1, h2, h3, h4, fun p hp hpN n => ?_, h6, h7,
    fun τ => ?_⟩
  · have := h5 p hp hpN n
    rwa [hp1, mul_one] at this
  · obtain ⟨ετ, gτ, e0, e1, e2, e3, e4, e5⟩ := h8 τ
    refine ⟨ετ, gτ, e0, e1, e2, e3, e4, fun p hp hpN n => ?_⟩
    have := e5 p hp hpN n
    rwa [hp1, mul_one] at this

end MetaMathlibExt.IntegralModelWeightOne
