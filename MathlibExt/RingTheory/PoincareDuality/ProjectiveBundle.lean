/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Deformation

/-!
# Hodge–Riemann relations for a projective-line-bundle-type extension

Let `S` be a Poincaré duality algebra of dimension `n` (`IsPoincareDualityAlgebra T n degS`) with
`ℓS ∈ T 1` satisfying the Hodge–Riemann relations `HR(ℓS)`, let `R` be a Poincaré duality algebra
of dimension `n + 1` (`IsPoincareDualityAlgebra A (n + 1) deg`), let `θ : S →ₐ[ℝ] R` map `T q`
into `A q`, and let `t ∈ R` satisfy `deg (t θ b) = degS b` for all `b ∈ S`. Consider the graded
family of subspaces `V q = θ (T q) + t θ (T (q - 1))` of `R` (`ProjectiveBundle.subspace`; only
`θ (T 0)` for `q = 0`).
We prove:

* `ProjectiveBundle.eventually_satisfiesHodgeRiemann`,
  `ProjectiveBundle.exists_satisfiesHodgeRiemann`: for all sufficiently small `ε > 0`, `V`
  satisfies `HR(θ ℓS + ε t)` in the sense of `SatisfiesHodgeRiemann`;
* `ProjectiveBundle.injOn_algHom`, `ProjectiveBundle.injOn_mulLeft_comp_algHom`: `θ` and
  `b ↦ t θ b` are injective on each `T q`;
* `ProjectiveBundle.map_inf_map_eq_bot`, `ProjectiveBundle.finrank_subspace`: the two summands of
  `V q` meet in `0`, so `dim V q = dim T q + dim T (q - 1)`;
* `ProjectiveBundle.mul_mem_subspace`: if moreover `t² = - t θ γ` for some `γ ∈ T 1`, then
  multiplication by `θ ℓS + c t` maps `V q` into `V (q + 1)` for every `c : ℝ`.

The proof computes the Hodge–Riemann form `Q_ε` of `θ ℓS + ε t` on `V q`. In the middle degree
`2 q = n + 1` the form does not depend on `ε`: `θ (T q)` is isotropic and pairs perfectly with
`t θ (T (q - 1))`, so the form is hyperbolic
(`SubspaceSignature.nondegenerate_and_sigPos_restrict_sup_of_isotropic`). For `2 q ≤ n`, write
`V q = θ (P q) ⊕ (θ (ℓS T (q - 1)) ⊕ t θ (T (q - 1)))` with `P q` the primitive subspace of
`S`. As `ε → 0⁺`, `Q_ε / ε` tends on `θ (P q)` to `(n + 1 - 2 q)` times the Hodge–Riemann form of
`S`, which is positive definite; the mixed terms are `O(ε)`; and on the second summand `Q_ε` tends
to a hyperbolic form, by hard Lefschetz for `S`. Rescaling the first summand by `ε^(-1/2)`
(`SubspaceSignature.eventually_nondegenerate_and_sigPos_restrict_sup_of_rescale`) gives a
nondegenerate form with positive index `dim P q + dim T (q - 1) = dim T q`, which is the required
`∑_{i ≤ q} (-1)^i dim V (q - i)`.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open Module Finset Filter Topology

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

namespace SubspaceSignature

/-- **Hyperbolic block.** Let $B$ be a symmetric bilinear form on a finite-dimensional real vector
space $M$, and $Y$, $Z$ subspaces of $M$ such that $B(x, y) = 0$ for all $x, y \in Y$ and the
pairing $Y \times Z \to \mathbb{R}$, $(y, z) \mapsto B(y, z)$, has trivial left and right kernels.
Then the restriction of $B$ to $Y + Z$ ($Y \vee Z$) is nondegenerate, its positive index
(`sigPos`, of $x \mapsto B(x, x)$) is $\dim Y$, and $\dim Y = \dim Z$. -/
theorem nondegenerate_and_sigPos_restrict_sup_of_isotropic [FiniteDimensional ℝ M]
    {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) {Y Z : Submodule ℝ M}
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, B x y = 0) (hl : ∀ y ∈ Y, (∀ z ∈ Z, B y z = 0) → y = 0)
    (hr : ∀ z ∈ Z, (∀ y ∈ Y, B y z = 0) → z = 0) :
    (B.restrict (Y ⊔ Z)).Nondegenerate ∧
      sigPos (B.restrict (Y ⊔ Z)).toQuadraticMap = finrank ℝ Y ∧
      finrank ℝ Y = finrank ℝ Z := by
  have hnd : (B.restrict (Y ⊔ Z)).Nondegenerate := by
    rw [nondegenerate_restrict_iff B hB]
    intro x hx hxw
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hz0 : z = 0 := hr z hz fun y' hy' => by
      have h := hxw y' (Submodule.mem_sup_left hy')
      rw [map_add, LinearMap.add_apply, hY y hy y' hy', zero_add, hB.eq] at h
      exact h
    subst hz0
    rw [add_zero]
    exact hl y hy fun z' hz' => by simpa using hxw z' (Submodule.mem_sup_right hz')
  have hinf : Y ⊓ Z = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxY, hxZ⟩
    exact (Submodule.mem_bot ℝ).mpr (hr x hxZ fun y hy => hY y hy x hxY)
  have h1 : finrank ℝ Y ≤ finrank ℝ Z := by
    have hinj : Function.Injective (B.domRestrict₁₂ Y Z) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (hl y y.2 fun z hz => by
        exact LinearMap.congr_fun hy ⟨z, hz⟩))
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj
  have h2 : finrank ℝ Z ≤ finrank ℝ Y := by
    have hinj : Function.Injective (B.domRestrict₁₂ Y Z).flip := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (hr z z.2 fun y hy => by
        exact LinearMap.congr_fun hz ⟨y, hy⟩))
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj
  have hsup : finrank ℝ ↥(Y ⊔ Z) = finrank ℝ Y + finrank ℝ Z := by
    have := Submodule.finrank_sup_add_finrank_inf_eq Y Z
    rw [hinf, finrank_bot, add_zero] at this
    exact this
  have hp : sigPos (B.restrict (Y ⊔ Z)).toQuadraticMap + finrank ℝ Y ≤ finrank ℝ ↥(Y ⊔ Z) :=
    QuadraticForm.sigPos_restrict_add_finrank_le (Q := B.toQuadraticMap) le_sup_left
      fun x hx => by simp [hY x hx x hx]
  have hn : sigPos ((-B).restrict (Y ⊔ Z)).toQuadraticMap + finrank ℝ Y ≤
      finrank ℝ ↥(Y ⊔ Z) :=
    QuadraticForm.sigPos_restrict_add_finrank_le (Q := (-B).toQuadraticMap) le_sup_left
      fun x hx => by simp [hY x hx x hx]
  have hs := sigPos_add_sigNeg_restrict B hB hnd
  rw [sigNeg_restrict] at hs
  exact ⟨hnd, by omega, by omega⟩

/-- **Rescaling limit for a two-block form.** Let $B_\varepsilon$ (`B ε`) be symmetric bilinear
forms on a finite-dimensional real vector space $M$, one for each $\varepsilon \in \mathbb{R}$, let
$C_1$, $C_2$ be symmetric bilinear forms on $M$, and $X_1$, $X_2$ subspaces of $M$ with
$X_1 \cap X_2 = 0$. Suppose that, as $\varepsilon \to 0^+$,
$B_\varepsilon(x, y)/\varepsilon \to C_1(x, y)$ for $x, y \in X_1$,
$B_\varepsilon(x, y)/\sqrt{\varepsilon} \to 0$ for $x \in X_1$, $y \in X_2$, and
$B_\varepsilon(x, y) \to C_2(x, y)$ for $x, y \in X_2$, and that the restrictions of $C_1$ to $X_1$
and of $C_2$ to $X_2$ are nondegenerate. Then for all sufficiently small $\varepsilon > 0$, the
restriction of $B_\varepsilon$ to $X_1 + X_2$ ($X_1 \vee X_2$) is nondegenerate and its positive
index (`sigPos`) is the sum of the positive indices of the restrictions of $C_1$ to $X_1$ and of
$C_2$ to $X_2$. -/
theorem eventually_nondegenerate_and_sigPos_restrict_sup_of_rescale [FiniteDimensional ℝ M]
    {B : ℝ → LinearMap.BilinForm ℝ M} (hB : ∀ ε, (B ε).IsSymm)
    {C₁ C₂ : LinearMap.BilinForm ℝ M} (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm)
    {X₁ X₂ : Submodule ℝ M} (hX : X₁ ⊓ X₂ = ⊥)
    (h₁ : ∀ x ∈ X₁, ∀ y ∈ X₁, Tendsto (fun ε => B ε x y / ε) (𝓝[>] 0) (𝓝 (C₁ x y)))
    (h₁₂ : ∀ x ∈ X₁, ∀ y ∈ X₂, Tendsto (fun ε => B ε x y / √ε) (𝓝[>] 0) (𝓝 0))
    (h₂ : ∀ x ∈ X₂, ∀ y ∈ X₂, Tendsto (fun ε => B ε x y) (𝓝[>] 0) (𝓝 (C₂ x y)))
    (hnd₁ : (C₁.restrict X₁).Nondegenerate) (hnd₂ : (C₂.restrict X₂).Nondegenerate) :
    ∀ᶠ ε in 𝓝[>] 0, ((B ε).restrict (X₁ ⊔ X₂)).Nondegenerate ∧
      sigPos ((B ε).restrict (X₁ ⊔ X₂)).toQuadraticMap =
        sigPos (C₁.restrict X₁).toQuadraticMap + sigPos (C₂.restrict X₂).toQuadraticMap := by
  let f : ℝ → (X₁ × X₂) →ₗ[ℝ] M := fun ε => ((√ε)⁻¹ • X₁.subtype).coprod X₂.subtype
  have hf : ∀ ε (x : X₁ × X₂), f ε x = (√ε)⁻¹ • (x.1 : M) + x.2 := fun ε x => rfl
  let Bt : ℝ → LinearMap.BilinForm ℝ (X₁ × X₂) := fun ε => (B ε).compl₁₂ (f ε) (f ε)
  let B₀ : LinearMap.BilinForm ℝ (X₁ × X₂) :=
    (C₁.restrict X₁).compl₁₂ (LinearMap.fst ℝ X₁ X₂) (LinearMap.fst ℝ X₁ X₂) +
      (C₂.restrict X₂).compl₁₂ (LinearMap.snd ℝ X₁ X₂) (LinearMap.snd ℝ X₁ X₂)
  have hB₀ : ∀ x y : X₁ × X₂, B₀ x y = C₁ x.1 y.1 + C₂ x.2 y.2 := fun x y => rfl
  have hBt : ∀ ε, 0 < ε → ∀ x y : X₁ × X₂, Bt ε x y = B ε x.1 y.1 / ε + B ε x.1 y.2 / √ε +
      B ε y.1 x.2 / √ε + B ε x.2 y.2 := by
    intro ε hε x y
    have hs : (√ε)⁻¹ * (√ε)⁻¹ = ε⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hε.le]
    change B ε (f ε x) (f ε y) = _
    rw [hf, hf, (hB ε).eq (y.1 : M) (x.2 : M)]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      div_eq_mul_inv]
    rw [← hs]
    ring
  have hlim : ∀ x y : X₁ × X₂, Tendsto (fun ε => Bt ε x y) (𝓝[>] 0) (𝓝 (B₀ x y)) := by
    intro x y
    have h := (((h₁ _ x.1.2 _ y.1.2).add (h₁₂ _ x.1.2 _ y.2.2)).add
      (h₁₂ _ y.1.2 _ x.2.2)).add (h₂ _ x.2.2 _ y.2.2)
    rw [add_zero, add_zero, ← hB₀] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hBt ε hε x y).symm
  have hBts : ∀ ε, (Bt ε).IsSymm := fun ε => ⟨fun x y => (hB ε).eq _ _⟩
  have hB₀s : B₀.IsSymm := ⟨fun x y => by rw [hB₀, hB₀, hC₁.eq, hC₂.eq]⟩
  have hc := LinearMap.isCompl_range_inl_inr (R := ℝ) (M := X₁) (M₂ := X₂)
  have horth : ∀ x ∈ LinearMap.range (LinearMap.inl ℝ X₁ X₂),
      ∀ y ∈ LinearMap.range (LinearMap.inr ℝ X₁ X₂), B₀ x y = 0 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hB₀]
    simp
  let e₁ := LinearEquiv.ofInjective _ (LinearMap.inl_injective (R := ℝ) (M := X₁) (M₂ := X₂))
  let e₂ := LinearEquiv.ofInjective _ (LinearMap.inr_injective (R := ℝ) (M := X₁) (M₂ := X₂))
  have he₁ : ∀ a b, (B₀.restrict _) (e₁ a) (e₁ b) = 1 * (C₁.restrict X₁) a b := by
    intro a b
    change B₀ (LinearMap.inl ℝ X₁ X₂ a) (LinearMap.inl ℝ X₁ X₂ b) = _
    rw [hB₀]
    simp
  have he₂ : ∀ a b, (B₀.restrict _) (e₂ a) (e₂ b) = 1 * (C₂.restrict X₂) a b := by
    intro a b
    change B₀ (LinearMap.inr ℝ X₁ X₂ a) (LinearMap.inr ℝ X₁ X₂ b) = _
    rw [hB₀]
    simp
  have hsig₀ : sigPos B₀.toQuadraticMap = sigPos (C₁.restrict X₁).toQuadraticMap +
      sigPos (C₂.restrict X₂).toQuadraticMap := by
    rw [LinearMap.BilinForm.sigPos_eq_add_of_isCompl hB₀s hc horth,
      LinearMap.BilinForm.sigPos_eq_of_map_eq_mul_of_pos e₁ one_pos he₁,
      LinearMap.BilinForm.sigPos_eq_of_map_eq_mul_of_pos e₂ one_pos he₂]
  have hnd₀ : B₀.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_of_isCompl hB₀s hc horth,
      LinearMap.BilinForm.nondegenerate_iff_of_map_eq_mul e₁ one_ne_zero he₁,
      LinearMap.BilinForm.nondegenerate_iff_of_map_eq_mul e₂ one_ne_zero he₂]
    exact ⟨hnd₁, hnd₂⟩
  filter_upwards [LinearMap.BilinForm.eventually_nhdsGT_nondegenerate_and_sig_eq (B := Bt) hlim
    (fun ε _ => hBts ε) hB₀s hnd₀, self_mem_nhdsWithin] with ε hε hpos
  have hε' : 0 < ε := hpos
  have hs0 : √ε ≠ 0 := (Real.sqrt_pos.mpr hε').ne'
  have hmem : ∀ x, f ε x ∈ X₁ ⊔ X₂ := fun x => by
    rw [hf]
    exact Submodule.add_mem_sup (X₁.smul_mem _ x.1.2) x.2.2
  have hbij : Function.Bijective (LinearMap.codRestrict (X₁ ⊔ X₂) (f ε) hmem) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : (√ε)⁻¹ • (x.1 : M) + x.2 = 0 := by
        rw [← hf]
        exact congrArg Subtype.val hx
      have h1 : (√ε)⁻¹ • (x.1 : M) ∈ X₁ ⊓ X₂ :=
        ⟨X₁.smul_mem _ x.1.2, by rw [eq_neg_of_add_eq_zero_left hx']; exact neg_mem x.2.2⟩
      rw [hX, Submodule.mem_bot, smul_eq_zero] at h1
      have hx1 : (x.1 : M) = 0 := h1.resolve_left (inv_ne_zero hs0)
      rw [hx1, smul_zero, zero_add] at hx'
      exact Prod.ext (Subtype.ext hx1) (Subtype.ext hx')
    · rintro ⟨z, hz⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      refine ⟨(⟨√ε • a, X₁.smul_mem _ ha⟩, ⟨b, hb⟩), Subtype.ext ?_⟩
      change f ε _ = a + b
      rw [hf]
      simp [inv_smul_smul₀ hs0]
  let g := LinearEquiv.ofBijective _ hbij
  have hg : ∀ x y, ((B ε).restrict (X₁ ⊔ X₂)) (g x) (g y) = 1 * Bt ε x y :=
    fun x y => (one_mul _).symm
  refine ⟨(LinearMap.BilinForm.nondegenerate_iff_of_map_eq_mul g one_ne_zero hg).mpr hε.1, ?_⟩
  rw [LinearMap.BilinForm.sigPos_eq_of_map_eq_mul_of_pos g one_pos hg, hε.2.1, hsig₀]

end SubspaceSignature

/-! ### Polynomials in `ε` near `0⁺` -/

private theorem tendsto_sum_pow_mul (a : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun ε : ℝ => ∑ j ∈ range k, ε ^ j * a j) (𝓝[>] 0)
      (𝓝 (∑ j ∈ range k, (0 : ℝ) ^ j * a j)) :=
  ((show Continuous fun ε : ℝ => ∑ j ∈ range k, ε ^ j * a j by fun_prop).tendsto
    0).mono_left nhdsWithin_le_nhds

private theorem tendsto_sum_pow_mul_zero (a : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun ε : ℝ => ∑ j ∈ range (k + 1), ε ^ j * a j) (𝓝[>] 0) (𝓝 (a 0)) := by
  have h := tendsto_sum_pow_mul a (k + 1)
  rwa [sum_range_succ', sum_eq_zero (fun j _ => by simp), zero_add, pow_zero, one_mul] at h

private theorem sum_pow_mul_eq {a : ℕ → ℝ} (ha : a 0 = 0) (k : ℕ) (ε : ℝ) :
    ∑ j ∈ range k, ε ^ j * a j = ε * ∑ j ∈ range (k - 1), ε ^ j * a (j + 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ', ha, mul_zero, add_zero, Nat.add_sub_cancel, mul_sum]
    exact sum_congr rfl fun j _ => by ring

private theorem tendsto_sum_pow_mul_div {a : ℕ → ℝ} (ha : a 0 = 0) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun ε : ℝ => (∑ j ∈ range k, ε ^ j * a j) / ε) (𝓝[>] 0) (𝓝 (a 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have h := tendsto_sum_pow_mul (fun j => a (j + 1)) (k + 1)
  rw [sum_range_succ'] at h
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul, sum_const_zero, pow_zero, one_mul, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [sum_pow_mul_eq ha, mul_div_cancel_left₀ _ (ne_of_gt hε)]
  rfl

private theorem tendsto_sum_pow_mul_div_sqrt {a : ℕ → ℝ} (ha : a 0 = 0) (k : ℕ) :
    Tendsto (fun ε : ℝ => (∑ j ∈ range k, ε ^ j * a j) / √ε) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.sqrt_zero] at this
  have h := h1.mul (tendsto_sum_pow_mul (fun j => a (j + 1)) (k - 1))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [sum_pow_mul_eq ha, mul_div_right_comm, Real.div_sqrt]

/-! ### Expansion of the Hodge–Riemann pairing of `ℓ + ε t` -/

private theorem hodgeRiemannPairing_add_smul_eq_sum {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (r q : ℕ) (ℓ t : R) (ε : ℝ) (u v : R) :
    hodgeRiemannPairing r deg (ℓ + ε • t) q u v = ∑ j ∈ range (r - 2 * q + 1), ε ^ j *
      ((-1 : ℝ) ^ q * ((r - 2 * q).choose j) * deg (u * (t ^ j * ℓ ^ (r - 2 * q - j) * v))) := by
  rw [hodgeRiemannPairing_apply, add_comm ℓ, add_pow, Finset.sum_mul, Finset.mul_sum, map_sum,
    Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_pow]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  rw [show u * (t ^ j * ℓ ^ (r - 2 * q - j) * (((r - 2 * q).choose j : ℕ) : R) * v) =
      ((r - 2 * q).choose j) • (u * (t ^ j * ℓ ^ (r - 2 * q - j) * v)) by
    rw [nsmul_eq_mul]; ring, map_nsmul, nsmul_eq_mul]
  ring

/-- The bilinear form `(a, b) ↦ deg (a z b)`. -/
private noncomputable def mulPairing {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (z : R) : LinearMap.BilinForm ℝ R :=
  LinearMap.mk₂ ℝ (fun a b => deg (a * (z * b)))
    (fun a a' b => by simp [add_mul])
    (fun c a b => by simp [mul_left_comm])
    (fun a b b' => by simp [mul_add])
    (fun c a b => by simp [mul_left_comm])

private theorem mulPairing_apply {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (z a b : R) : mulPairing deg z a b = deg (a * (z * b)) :=
  rfl

private theorem mulPairing_isSymm {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (z : R) : (mulPairing deg z).IsSymm :=
  ⟨fun a b => by
    simp only [mulPairing_apply]
    congr 1
    ring⟩

namespace ProjectiveBundle

variable {S R : Type*} [CommRing S] [Algebra ℝ S] [CommRing R] [Algebra ℝ R]

/-- The grading shifted up by one: `gradingShift T 0 = 0` and `gradingShift T (q + 1) = T q`. -/
def gradingShift (T : ℕ → Submodule ℝ S) : ℕ → Submodule ℝ S
  | 0 => ⊥
  | q + 1 => T q

/-- `gradingShift T 0 = 0`. -/
@[simp]
theorem gradingShift_zero (T : ℕ → Submodule ℝ S) : gradingShift T 0 = ⊥ :=
  rfl

/-- `gradingShift T (q + 1) = T q`. -/
@[simp]
theorem gradingShift_succ (T : ℕ → Submodule ℝ S) (q : ℕ) : gradingShift T (q + 1) = T q :=
  rfl

/-- The graded family `V q = θ (T q) + t θ (T (q - 1))` of subspaces of `R` (with only the first
summand for `q = 0`), the image of `S ⊕ S` under `(a, b) ↦ θ a + t θ b` in degree `q`. -/
def subspace (θ : S →ₐ[ℝ] R) (t : R) (T : ℕ → Submodule ℝ S) (q : ℕ) : Submodule ℝ R :=
  (T q).map θ.toLinearMap ⊔ (gradingShift T q).map (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap)

variable {T : ℕ → Submodule ℝ S} {n : ℕ} {degS : S →ₗ[ℝ] ℝ} {A : ℕ → Submodule ℝ R}
  {deg : R →ₗ[ℝ] ℝ} {θ : S →ₐ[ℝ] R} {t : R}

private theorem injOn_of_eq_zero {M M' : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup M']
    [Module ℝ M'] {f : M →ₗ[ℝ] M'} {W : Submodule ℝ M} (h : ∀ x ∈ W, f x = 0 → x = 0) :
    Set.InjOn f W := fun x hx y hy hxy =>
  sub_eq_zero.mp (h _ (sub_mem hx hy) (by rw [map_sub, hxy, sub_self]))

/-- Let $S$ be a Poincaré duality algebra of dimension $n$ with grading $T$ (pieces $T^q$, `T q`)
and degree map $\operatorname{deg}_S$ (`IsPoincareDualityAlgebra T n degS`), $R$ a commutative
$\mathbb{R}$-algebra with a linear map $\operatorname{deg} : R \to \mathbb{R}$ (`deg`),
$\theta : S \to R$ an $\mathbb{R}$-algebra map and $t \in R$ with
$\operatorname{deg}(t\,\theta(b)) = \operatorname{deg}_S(b)$ for all $b \in S$. Then $\theta$ is
injective on $T^q$ for every $q \in \mathbb{N}$. -/
theorem injOn_algHom (hS : IsPoincareDualityAlgebra T n degS)
    (hdeg : ∀ b, deg (t * θ b) = degS b) (q : ℕ) : Set.InjOn θ.toLinearMap (T q) := by
  refine injOn_of_eq_zero fun a ha h0 => ?_
  rw [AlgHom.toLinearMap_apply] at h0
  by_cases hq : q ≤ n
  · refine hS.eq_zero_of_deg_mul q hq a ha fun b _ => ?_
    rw [← hdeg, map_mul θ, h0, zero_mul, mul_zero, map_zero]
  · exact hS.eq_zero_of_lt (by omega) ha

/-- Let $S$ be a Poincaré duality algebra of dimension $n$ with grading $T$ (pieces $T^q$, `T q`)
and degree map $\operatorname{deg}_S$ (`IsPoincareDualityAlgebra T n degS`), $R$ a commutative
$\mathbb{R}$-algebra with a linear map $\operatorname{deg} : R \to \mathbb{R}$ (`deg`),
$\theta : S \to R$ an $\mathbb{R}$-algebra map and $t \in R$ with
$\operatorname{deg}(t\,\theta(b)) = \operatorname{deg}_S(b)$ for all $b \in S$. Then
$b \mapsto t\,\theta(b)$ is injective on $T^q$ for every $q \in \mathbb{N}$. -/
theorem injOn_mulLeft_comp_algHom (hS : IsPoincareDualityAlgebra T n degS)
    (hdeg : ∀ b, deg (t * θ b) = degS b) (q : ℕ) :
    Set.InjOn (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap) (T q) := by
  refine injOn_of_eq_zero fun b hb h0 => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply] at h0
  by_cases hq : q ≤ n
  · refine hS.eq_zero_of_deg_mul q hq b hb fun c _ => ?_
    rw [← hdeg, map_mul θ, ← mul_assoc, h0, zero_mul, map_zero]
  · exact hS.eq_zero_of_lt (by omega) hb

/-- Let $S$ be a Poincaré duality algebra of dimension $n$ with grading $T$ (pieces $T^q$, `T q`)
and degree map $\operatorname{deg}_S$ (`IsPoincareDualityAlgebra T n degS`), and $R$ a Poincaré
duality algebra of dimension $n + 1$ with grading $A$ (pieces $A^q$, `A q`) and degree map
$\operatorname{deg}$ (`IsPoincareDualityAlgebra A (n + 1) deg`). If an $\mathbb{R}$-algebra map
$\theta : S \to R$ satisfies $\theta(T^q) \subseteq A^q$ for every $q$, then
$\operatorname{deg}(\theta(x)) = 0$ for every $x \in S$. -/
theorem deg_algHom_eq_zero (hS : IsPoincareDualityAlgebra T n degS)
    (hA : IsPoincareDualityAlgebra A (n + 1) deg) (hθA : ∀ q, ∀ a ∈ T q, θ a ∈ A q) (x : S) :
    deg (θ x) = 0 := by
  rw [← hS.sum_proj x, map_sum, map_sum]
  refine sum_eq_zero fun q hq => hA.deg_eq_zero q ?_ _ (hθA q _ (hS.proj_mem q x))
  rw [Finset.mem_range] at hq
  omega

/-- Let $S$ be a Poincaré duality algebra of dimension $n$ with grading $T$ (pieces $T^q$, `T q`)
and degree map $\operatorname{deg}_S$ (`IsPoincareDualityAlgebra T n degS`), $R$ a Poincaré
duality algebra of dimension $n + 1$ with grading $A$ (pieces $A^q$, `A q`) and degree map
$\operatorname{deg}$ (`IsPoincareDualityAlgebra A (n + 1) deg`), $\theta : S \to R$ an
$\mathbb{R}$-algebra map with $\theta(T^q) \subseteq A^q$ for every $q$, and $t \in R$ with
$\operatorname{deg}(t\,\theta(b)) = \operatorname{deg}_S(b)$ for all $b \in S$. Then for every
$q$, $\theta(T^q) \cap t\,\theta(T^{q-1}) = 0$, with $T^{q-1}$ read as $0$ for $q = 0$
(`gradingShift T q`). -/
theorem map_inf_map_eq_bot (hS : IsPoincareDualityAlgebra T n degS)
    (hA : IsPoincareDualityAlgebra A (n + 1) deg) (hθA : ∀ q, ∀ a ∈ T q, θ a ∈ A q)
    (hdeg : ∀ b, deg (t * θ b) = degS b) (q : ℕ) :
    (T q).map θ.toLinearMap ⊓
      (gradingShift T q).map (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap) = ⊥ := by
  cases q with
  | zero => simp
  | succ q =>
    rw [eq_bot_iff]
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    simp only [gradingShift_succ, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply] at hb hab ⊢
    have hb0 : b = 0 := by
      by_cases hq : q ≤ n
      · refine hS.eq_zero_of_deg_mul q hq b hb fun c _ => ?_
        rw [← hdeg, map_mul θ, ← mul_assoc, hab, ← map_mul θ,
          deg_algHom_eq_zero hS hA hθA]
      · exact hS.eq_zero_of_lt (by omega) hb
    rw [hb0, map_zero, mul_zero] at hab
    rw [← hab]
    exact zero_mem _

private theorem finrank_map_gradingShift (hS : IsPoincareDualityAlgebra T n degS)
    (hdeg : ∀ b, deg (t * θ b) = degS b) (q : ℕ) :
    finrank ℝ (gradingShift T q) =
      finrank ℝ ((gradingShift T q).map (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap)) := by
  cases q with
  | zero => rw [gradingShift_zero, Submodule.map_bot, finrank_bot, finrank_bot]
  | succ q =>
    exact (SubspaceSignature.mapEquiv _ (injOn_mulLeft_comp_algHom hS hdeg q)).finrank_eq

private theorem eq_zero_of_deg_pow_mul (hS : IsPoincareDualityAlgebra T n degS) {ℓS : S}
    (hℓS : ℓS ∈ T 1) (hHL : HardLefschetz T n ℓS) {q : ℕ} (hq : 2 * q ≤ n) {c : S}
    (hc : c ∈ gradingShift T q)
    (h : ∀ b ∈ gradingShift T q, degS (ℓS ^ (n + 1 - 2 * q + 1) * c * b) = 0) : c = 0 := by
  cases q with
  | zero => simpa using hc
  | succ q =>
    simp only [gradingShift_succ] at hc h
    have hmem := hS.lefschetz_mem hℓS (q := q) (by omega) hc
    rw [show n + 1 - 2 * (q + 1) + 1 = n - 2 * q by omega] at h
    refine (hS.hardLefschetz_iff_injective hℓS).mp hHL q (by omega) c hc ?_
    refine hS.eq_zero_of_deg_mul (n - q) (by omega) _ hmem fun b hb => ?_
    rw [show n - (n - q) = q by omega] at hb
    exact h b hb

/-- Let $S$ be a Poincaré duality algebra of dimension $n$ with grading $T$ (pieces $T^q$, `T q`)
and degree map $\operatorname{deg}_S$ (`IsPoincareDualityAlgebra T n degS`), $R$ a Poincaré
duality algebra of dimension $n + 1$ with grading $A$ (pieces $A^q$, `A q`) and degree map
$\operatorname{deg}$ (`IsPoincareDualityAlgebra A (n + 1) deg`), $\theta : S \to R$ an
$\mathbb{R}$-algebra map with $\theta(T^q) \subseteq A^q$ for every $q$, and $t \in R$ with
$\operatorname{deg}(t\,\theta(b)) = \operatorname{deg}_S(b)$ for all $b \in S$. Then for every
$q$ the subspace $V^q = \theta(T^q) + t\,\theta(T^{q-1})$ of $R$ (`subspace θ t T q`) satisfies
$\dim V^q = \dim T^q + \dim T^{q-1}$, with $T^{q-1}$ read as $0$ for $q = 0$
(`gradingShift T q`). -/
theorem finrank_subspace (hS : IsPoincareDualityAlgebra T n degS)
    (hA : IsPoincareDualityAlgebra A (n + 1) deg) (hθA : ∀ q, ∀ a ∈ T q, θ a ∈ A q)
    (hdeg : ∀ b, deg (t * θ b) = degS b) (q : ℕ) :
    finrank ℝ (subspace θ t T q) = finrank ℝ (T q) + finrank ℝ (gradingShift T q) := by
  have := hA.finiteDimensional_algebra
  have h := Submodule.finrank_sup_add_finrank_inf_eq ((T q).map θ.toLinearMap)
    ((gradingShift T q).map (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap))
  rw [map_inf_map_eq_bot hS hA hθA hdeg, finrank_bot, add_zero,
    ← (SubspaceSignature.mapEquiv _ (injOn_algHom hS hdeg q)).finrank_eq] at h
  rw [finrank_map_gradingShift hS hdeg]
  exact h

/-- Let $S$ be a Poincaré duality algebra of dimension $n$ with grading $T$ (pieces $T^q$, `T q`)
and degree map $\operatorname{deg}_S$ (`IsPoincareDualityAlgebra T n degS`), $R$ a Poincaré
duality algebra of dimension $n + 1$ with grading $A$ (pieces $A^q$, `A q`) and degree map
$\operatorname{deg}$ (`IsPoincareDualityAlgebra A (n + 1) deg`), $\theta : S \to R$ an
$\mathbb{R}$-algebra map with $\theta(T^q) \subseteq A^q$ for every $q$, and $t \in R$ with
$\operatorname{deg}(t\,\theta(b)) = \operatorname{deg}_S(b)$ for all $b \in S$. Then for every
$q$ the subspace $V^{q+1} = \theta(T^{q+1}) + t\,\theta(T^q)$ of $R$ (`subspace θ t T (q + 1)`)
satisfies $\dim V^{q+1} = \dim T^{q+1} + \dim T^q$. -/
theorem finrank_subspace_succ (hS : IsPoincareDualityAlgebra T n degS)
    (hA : IsPoincareDualityAlgebra A (n + 1) deg) (hθA : ∀ q, ∀ a ∈ T q, θ a ∈ A q)
    (hdeg : ∀ b, deg (t * θ b) = degS b) (q : ℕ) :
    finrank ℝ (subspace θ t T (q + 1)) = finrank ℝ (T (q + 1)) + finrank ℝ (T q) :=
  finrank_subspace hS hA hθA hdeg (q + 1)

/-- Let $S$ be a Poincaré duality algebra of dimension $n$ with grading $T$ (pieces $T^q$, `T q`)
and degree map $\operatorname{deg}_S$ (`IsPoincareDualityAlgebra T n degS`), $R$ a commutative
$\mathbb{R}$-algebra, $\theta : S \to R$ an $\mathbb{R}$-algebra map, $t \in R$, and
$V^q = \theta(T^q) + t\,\theta(T^{q-1})$ (`subspace θ t T q`; only $\theta(T^0)$ for $q = 0$).
If $\ell_S, \gamma \in T^1$ (`ℓS`, `γ`) and $t^2 = -t\,\theta(\gamma)$, then for every
$c \in \mathbb{R}$ and every $q$, multiplication by $\theta(\ell_S) + c\,t$ maps $V^q$ into
$V^{q+1}$. -/
theorem mul_mem_subspace (hS : IsPoincareDualityAlgebra T n degS) {ℓS γ : S} (hℓS : ℓS ∈ T 1)
    (hγ : γ ∈ T 1) (htt : t * t = -(t * θ γ)) (c : ℝ) {q : ℕ} {x : R}
    (hx : x ∈ subspace θ t T q) : (θ ℓS + c • t) * x ∈ subspace θ t T (q + 1) := by
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  have hy : ℓS * b - c • (γ * b) ∈ gradingShift T (q + 1) := by
    cases q with
    | zero =>
      have hb0 : b = 0 := by simpa using hb
      simp [hb0]
    | succ q =>
      exact sub_mem (hS.mul_mem_succ hℓS hb) (Submodule.smul_mem _ _ (hS.mul_mem_succ hγ hb))
  refine Submodule.mem_sup.mpr ⟨θ (ℓS * a), ⟨_, hS.mul_mem_succ hℓS ha, rfl⟩,
    t * θ (c • a + (ℓS * b - c • (γ * b))),
    ⟨_, Submodule.add_mem _ (Submodule.smul_mem _ _ ha) hy, rfl⟩, ?_⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, map_add,
    map_sub, map_mul, Algebra.smul_def, AlgHom.commutes]
  linear_combination (-(algebraMap ℝ R c * θ b)) * htt

/-- **Hodge–Riemann relations for `V` and `θ ℓS + ε t`, `ε > 0` small.** Let `S` be a Poincaré
duality algebra of dimension `n` with `ℓS ∈ T 1` satisfying `HR(ℓS)`, let `R` be a Poincaré duality
algebra of dimension `n + 1`, and let `θ : S → R` be an algebra map with `θ (T q) ⊆ A q` and
`t ∈ R` with `deg (t θ b) = degS b` for all `b`. Then for all sufficiently small `ε > 0`, the
graded family `V q = θ (T q) + t θ (T (q - 1))` satisfies `HR(θ ℓS + ε t)`. -/
theorem eventually_satisfiesHodgeRiemann (hS : IsPoincareDualityAlgebra T n degS) {ℓS : S}
    (hℓS : ℓS ∈ T 1) (hHR : HodgeRiemann T n degS ℓS)
    (hA : IsPoincareDualityAlgebra A (n + 1) deg) (hθA : ∀ q, ∀ a ∈ T q, θ a ∈ A q)
    (hdeg : ∀ b, deg (t * θ b) = degS b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SatisfiesHodgeRiemann (n + 1) deg (θ ℓS + ε • t) (subspace θ t T) := by
  have := hA.finiteDimensional_algebra
  have hF1 := deg_algHom_eq_zero hS hA hθA
  have hHL := hS.hardLefschetz_of_hodgeRiemann hℓS hHR
  have hinjθ := injOn_algHom hS hdeg
  have hneg : ∀ q : ℕ, (-1 : ℝ) ^ q ≠ 0 := fun q => pow_ne_zero _ (by norm_num)
  have halt : ∀ q, altDimSum (subspace θ t T) q = finrank ℝ (T q) := by
    intro q
    induction q with
    | zero =>
      rw [altDimSum_zero, finrank_subspace hS hA hθA hdeg, gradingShift_zero, finrank_bot,
        add_zero]
    | succ q ih =>
      rw [altDimSum_succ, ih, finrank_subspace_succ hS hA hθA hdeg]
      push_cast
      ring
  have key : ∀ q, 2 * q ≤ n + 1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) q).restrict
        (subspace θ t T q)).Nondegenerate ∧
      sigPos ((hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) q).restrict
        (subspace θ t T q)).toQuadraticMap = finrank ℝ (T q) := by
    intro q hq
    rcases Nat.lt_or_ge n (2 * q) with hq' | hq'
    · -- the middle degree `2 q = n + 1`: the form does not depend on `ε`
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have hm : n + 1 - 2 * (q' + 1) = 0 := by omega
      refine Eventually.of_forall fun ε => ?_
      have hB : ∀ u v, hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) (q' + 1) u v =
          (-1) ^ (q' + 1) * deg (u * v) := fun u v => by
        rw [hodgeRiemannPairing_apply, hm, pow_zero, one_mul]
      have hY : ∀ x ∈ (T (q' + 1)).map θ.toLinearMap, ∀ y ∈ (T (q' + 1)).map θ.toLinearMap,
          hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) (q' + 1) x y = 0 := by
        rintro _ ⟨a, -, rfl⟩ _ ⟨a', -, rfl⟩
        rw [hB, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ← map_mul θ, hF1, mul_zero]
      have hl : ∀ y ∈ (T (q' + 1)).map θ.toLinearMap,
          (∀ z ∈ (T q').map (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap),
            hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) (q' + 1) y z = 0) → y = 0 := by
        rintro _ ⟨a, ha, rfl⟩ hz
        have ha0 : a = 0 := hS.eq_zero_of_deg_mul (q' + 1) (by omega) a ha fun b hb => by
          have h := hz _ ⟨b, by rwa [show n - (q' + 1) = q' by omega] at hb, rfl⟩
          simp only [hB, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            LinearMap.mulLeft_apply] at h
          rw [← hdeg, map_mul θ, show t * (θ a * θ b) = θ a * (t * θ b) by ring]
          exact (mul_eq_zero.mp h).resolve_left (hneg _)
        simp [ha0]
      have hr : ∀ z ∈ (T q').map (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap),
          (∀ y ∈ (T (q' + 1)).map θ.toLinearMap,
            hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) (q' + 1) y z = 0) → z = 0 := by
        rintro _ ⟨b, hb, rfl⟩ hy
        have hb0 : b = 0 := hS.eq_zero_of_deg_mul q' (by omega) b hb fun a ha => by
          have h := hy _ ⟨a, by rwa [show n - q' = q' + 1 by omega] at ha, rfl⟩
          simp only [hB, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            LinearMap.mulLeft_apply] at h
          rw [← hdeg, map_mul θ, show t * (θ b * θ a) = θ a * (t * θ b) by ring]
          exact (mul_eq_zero.mp h).resolve_left (hneg _)
        simp [hb0]
      obtain ⟨h1, h2, -⟩ := SubspaceSignature.nondegenerate_and_sigPos_restrict_sup_of_isotropic
        (hodgeRiemannPairing_isSymm (n + 1) deg (θ ℓS + ε • t) (q' + 1)) hY hl hr
      exact ⟨h1, h2.trans (SubspaceSignature.mapEquiv _ (hinjθ _)).finrank_eq.symm⟩
    · -- `2 q ≤ n`: rescaling limit
      have hm1 : 2 ≤ n + 1 - 2 * q + 1 := by omega
      have hsh : ∀ c ∈ gradingShift T q, ℓS * c ∈ T q := by
        intro c hc
        cases q with
        | zero =>
          have hc0 : c = 0 := by simpa using hc
          simp [hc0]
        | succ q => exact hS.mul_mem_succ hℓS hc
      have hTq : T q =
          primitive T n ℓS q ⊔ (gradingShift T q).map (LinearMap.mulLeft ℝ ℓS) := by
        cases q with
        | zero => rw [gradingShift_zero, Submodule.map_bot, sup_bot_eq, hS.primitive_zero hℓS]
        | succ q => exact (hS.primitive_sup_map hℓS hHL (by omega)).symm
      have hPinf : primitive T n ℓS q ⊓ (gradingShift T q).map (LinearMap.mulLeft ℝ ℓS) = ⊥ := by
        cases q with
        | zero => rw [gradingShift_zero, Submodule.map_bot, inf_bot_eq]
        | succ q => exact hS.primitive_inf_map hℓS hHL (by omega)
      have hPfin : finrank ℝ (primitive T n ℓS q) + finrank ℝ (gradingShift T q) =
          finrank ℝ (T q) := by
        cases q with
        | zero => rw [gradingShift_zero, finrank_bot, add_zero, hS.primitive_zero hℓS]
        | succ q => exact hS.finrank_primitive_add hℓS hHL (by omega)
      obtain ⟨X₁, hX₁⟩ : ∃ X, X = (primitive T n ℓS q).map θ.toLinearMap := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ X,
          X = ((gradingShift T q).map (LinearMap.mulLeft ℝ ℓS)).map θ.toLinearMap := ⟨_, rfl⟩
      obtain ⟨Z, hZ⟩ : ∃ X,
          X = (gradingShift T q).map (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap) := ⟨_, rfl⟩
      have hV : subspace θ t T q = X₁ ⊔ (Y ⊔ Z) := by
        rw [← sup_assoc, hX₁, hY, hZ, ← Submodule.map_sup, ← hTq]
        rfl
      have hdisj : X₁ ⊓ (Y ⊔ Z) = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx₁, hx⟩
        rw [hX₁] at hx₁
        rw [hY, hZ] at hx
        obtain ⟨p, hp, rfl⟩ := hx₁
        obtain ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, _, ⟨b, hb, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hx
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
          at hsum ⊢
        have hpc : p - ℓS * c ∈ T q := sub_mem (primitive_le T n ℓS q hp) (hsh c hc)
        have hw : θ.toLinearMap (p - ℓS * c) ∈ (T q).map θ.toLinearMap ⊓
            (gradingShift T q).map (LinearMap.mulLeft ℝ t ∘ₗ θ.toLinearMap) :=
          ⟨⟨_, hpc, rfl⟩, ⟨b, hb, by
            simp only [map_mul] at hsum
            simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
              map_sub, map_mul]
            linear_combination hsum⟩⟩
        rw [map_inf_map_eq_bot hS hA hθA hdeg, Submodule.mem_bot] at hw
        have hp' : p = ℓS * c := sub_eq_zero.mp (hinjθ q hpc (zero_mem _) (by simpa using hw))
        have hpP : p ∈ primitive T n ℓS q ⊓ (gradingShift T q).map (LinearMap.mulLeft ℝ ℓS) :=
          ⟨hp, c, hc, hp'.symm⟩
        rw [hPinf, Submodule.mem_bot] at hpP
        simp [hpP]
      -- the coefficients of the expansion in powers of `ε`
      obtain ⟨a, ha⟩ : ∃ a : R → R → ℕ → ℝ, ∀ u v j, a u v j = (-1 : ℝ) ^ q *
          (((n + 1 - 2 * q).choose j : ℕ) : ℝ) *
            deg (u * (t ^ j * (θ ℓS) ^ (n + 1 - 2 * q - j) * v)) := ⟨_, fun _ _ _ => rfl⟩
      have hexp : ∀ (ε : ℝ) u v, hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) q u v =
          ∑ j ∈ range (n + 1 - 2 * q + 1), ε ^ j * a u v j := fun ε u v => by
        simp only [ha]
        exact hodgeRiemannPairing_add_smul_eq_sum deg (n + 1) q (θ ℓS) t ε u v
      have ha0 : ∀ u v, a u v 0 = hodgeRiemannPairing (n + 1) deg (θ ℓS) q u v := by
        intro u v
        simp [ha, hodgeRiemannPairing_apply]
      obtain ⟨C₁, hC₁⟩ : ∃ C : LinearMap.BilinForm ℝ R, ∀ u v, C u v = (-1 : ℝ) ^ q *
          ((n + 1 - 2 * q : ℕ) : ℝ) * deg (u * (t ^ 1 * (θ ℓS) ^ (n + 1 - 2 * q - 1) * v)) :=
        ⟨((-1 : ℝ) ^ q * ((n + 1 - 2 * q : ℕ) : ℝ)) •
          mulPairing deg (t ^ 1 * (θ ℓS) ^ (n + 1 - 2 * q - 1)), fun u v => rfl⟩
      have hC₁s : C₁.IsSymm := ⟨fun u v => by
        rw [hC₁, hC₁]
        ring_nf⟩
      have ha1 : ∀ u v, a u v 1 = C₁ u v := by
        intro u v
        rw [ha, hC₁, Nat.choose_one_right]
      obtain ⟨C₂, hC₂⟩ : ∃ C, C = hodgeRiemannPairing (n + 1) deg (θ ℓS) q := ⟨_, rfl⟩
      have hC₂s : C₂.IsSymm := hC₂ ▸ hodgeRiemannPairing_isSymm (n + 1) deg (θ ℓS) q
      have ha0' : ∀ u v, a u v 0 = C₂ u v := fun u v => by rw [ha0, hC₂]
      -- `C₁` is positive definite on `X₁`
      have hpos : ∀ x ∈ X₁, x ≠ 0 → 0 < C₁ x x := by
        intro x hx hx0
        rw [hX₁] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have hp0 : p ≠ 0 := by rintro rfl; simp at hx0
        have hQ := hodgeRiemann_iff_primitive.mp hHR q hq' p hp hp0
        rw [hodgeRiemannPairing_apply] at hQ
        rw [hC₁, AlgHom.toLinearMap_apply, show n + 1 - 2 * q - 1 = n - 2 * q by omega,
          show θ p * (t ^ 1 * θ ℓS ^ (n - 2 * q) * θ p) = t * θ (p * (ℓS ^ (n - 2 * q) * p)) by
            simp only [map_mul, map_pow]; ring, hdeg]
        have hm0 : (0 : ℝ) < ((n + 1 - 2 * q : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < n + 1 - 2 * q by omega)
        nlinarith
      have hnd₁ : (C₁.restrict X₁).Nondegenerate := by
        refine (SubspaceSignature.nondegenerate_restrict_iff C₁ hC₁s X₁).mpr
          fun x hx h => by_contra fun hne => ?_
        have := hpos x hx hne
        rw [h x hx] at this
        exact lt_irrefl _ this
      have hsig₁ := (SubspaceSignature.sigPos_restrict_eq_finrank_iff C₁ X₁).mpr hpos
      -- `C₂` is hyperbolic on `Y ⊔ Z`
      have hC₂Z : ∀ c b : S, C₂ (θ (ℓS * c)) (t * θ b) =
          (-1) ^ q * degS (ℓS ^ (n + 1 - 2 * q + 1) * c * b) := fun c b => by
        rw [hC₂, hodgeRiemannPairing_apply,
          show θ (ℓS * c) * (θ ℓS ^ (n + 1 - 2 * q) * (t * θ b)) =
            t * θ (ℓS ^ (n + 1 - 2 * q + 1) * c * b) by simp only [map_mul, map_pow]; ring, hdeg]
      have hiso₁ : ∀ x ∈ Y, ∀ y ∈ Y, C₂ x y = 0 := by
        rw [hY]
        rintro _ ⟨_, ⟨c, -, rfl⟩, rfl⟩ _ ⟨_, ⟨c', -, rfl⟩, rfl⟩
        simp only [hC₂, hodgeRiemannPairing_apply, AlgHom.toLinearMap_apply,
          LinearMap.mulLeft_apply]
        rw [← map_pow θ, ← map_mul θ, ← map_mul θ, hF1, mul_zero]
      have hiso₂ : ∀ y ∈ Y, (∀ z ∈ Z, C₂ y z = 0) → y = 0 := by
        rw [hY, hZ]
        rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩ hz
        have hc0 : c = 0 := eq_zero_of_deg_pow_mul hS hℓS hHL hq' hc fun b hb => by
          have h := hz _ ⟨b, hb, rfl⟩
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            LinearMap.mulLeft_apply] at h
          rw [hC₂Z] at h
          exact (mul_eq_zero.mp h).resolve_left (hneg _)
        simp [hc0]
      have hiso₃ : ∀ z ∈ Z, (∀ y ∈ Y, C₂ y z = 0) → z = 0 := by
        rw [hY, hZ]
        rintro _ ⟨b, hb, rfl⟩ hy
        have hb0 : b = 0 := eq_zero_of_deg_pow_mul hS hℓS hHL hq' hb fun c hc => by
          have h := hy _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            LinearMap.mulLeft_apply] at h
          rw [hC₂Z, mul_right_comm _ c b] at h
          exact (mul_eq_zero.mp h).resolve_left (hneg _)
        simp [hb0]
      obtain ⟨hnd₂, hsig₂, hYZ⟩ :=
        SubspaceSignature.nondegenerate_and_sigPos_restrict_sup_of_isotropic
          hC₂s hiso₁ hiso₂ hiso₃
      -- orthogonality of `X₁` and `Y ⊔ Z` for `C₂`
      have horth : ∀ x ∈ X₁, ∀ y ∈ Y ⊔ Z, C₂ x y = 0 := by
        intro x hx y hy
        rw [hX₁] at hx
        rw [hY, hZ] at hy
        obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨_, ⟨_, ⟨c, -, rfl⟩, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
        have hp' := (mem_primitive.mp hp).2
        rw [show n - 2 * q + 1 = n + 1 - 2 * q by omega] at hp'
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
          map_add, map_mul, hC₂, hodgeRiemannPairing_apply]
        rw [show θ p * (θ ℓS ^ (n + 1 - 2 * q) * (θ ℓS * θ c)) =
            θ (p * (ℓS ^ (n + 1 - 2 * q) * (ℓS * c))) by simp only [map_mul, map_pow],
          show θ p * (θ ℓS ^ (n + 1 - 2 * q) * (t * θ b)) =
            t * θ (ℓS ^ (n + 1 - 2 * q) * p * b) by simp only [map_mul, map_pow]; ring,
          hF1, hdeg, hp']
        simp
      have hBL := SubspaceSignature.eventually_nondegenerate_and_sigPos_restrict_sup_of_rescale
        (B := fun ε => hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) q)
        (fun ε => hodgeRiemannPairing_isSymm _ _ _ _) hC₁s hC₂s hdisj ?_ ?_ ?_ hnd₁ hnd₂
      · filter_upwards [hBL] with ε hε
        rw [hV]
        refine ⟨hε.1, ?_⟩
        rw [hε.2, hsig₁, hsig₂, hYZ, hZ, ← finrank_map_gradingShift hS hdeg, hX₁,
          ← (SubspaceSignature.mapEquiv _
            ((hinjθ q).mono fun x hx => primitive_le T n ℓS q hx)).finrank_eq]
        exact hPfin
      · intro x hx y hy
        simp only [hexp, ← ha1]
        refine tendsto_sum_pow_mul_div ?_ hm1
        rw [hX₁] at hx hy
        obtain ⟨p, -, rfl⟩ := hx
        obtain ⟨p', -, rfl⟩ := hy
        rw [ha0, hodgeRiemannPairing_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
          ← map_pow θ, ← map_mul θ, ← map_mul θ, hF1, mul_zero]
      · intro x hx y hy
        simp only [hexp]
        refine tendsto_sum_pow_mul_div_sqrt ?_ _
        rw [ha0']
        exact horth x hx y hy
      · intro x _ y _
        simp only [hexp]
        rw [← ha0']
        exact tendsto_sum_pow_mul_zero _ _
  have hfin : ∀ q ∈ Finset.range (n + 2), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * q ≤ n + 1 →
      ((hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) q).restrict
        (subspace θ t T q)).Nondegenerate ∧
      sigPos ((hodgeRiemannPairing (n + 1) deg (θ ℓS + ε • t) q).restrict
        (subspace θ t T q)).toQuadraticMap = finrank ℝ (T q) := by
    intro q _
    by_cases hq : 2 * q ≤ n + 1
    · filter_upwards [key q hq] with ε h _ using h
    · exact Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [(eventually_all_finset _).2 hfin] with ε hε q hq
  obtain ⟨h1, h2⟩ := hε q (Finset.mem_range.mpr (by omega)) hq
  exact ⟨h1, by rw [h2, halt]⟩

/-- **Hodge–Riemann relations for `V` and `θ ℓS + ε t`, explicit form.** Under the hypotheses of
`eventually_satisfiesHodgeRiemann`, there is `ε₀ > 0` such that for every `0 < ε < ε₀` the
graded family `V q = θ (T q) + t θ (T (q - 1))` satisfies `HR(θ ℓS + ε t)`. -/
theorem exists_satisfiesHodgeRiemann (hS : IsPoincareDualityAlgebra T n degS) {ℓS : S}
    (hℓS : ℓS ∈ T 1) (hHR : HodgeRiemann T n degS ℓS)
    (hA : IsPoincareDualityAlgebra A (n + 1) deg) (hθA : ∀ q, ∀ a ∈ T q, θ a ∈ A q)
    (hdeg : ∀ b, deg (t * θ b) = degS b) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      SatisfiesHodgeRiemann (n + 1) deg (θ ℓS + ε • t) (subspace θ t T) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_satisfiesHodgeRiemann hS hℓS hHR hA hθA hdeg)
  exact ⟨u, hu, fun ε h1 h2 => hsub ⟨h1, h2⟩⟩

end ProjectiveBundle

end MathlibExt.RingTheory.PoincareDuality
