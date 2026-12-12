/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyPullback

/-!
# Composition of isogenies

Let `φ : W₁ → W₂` and `ψ : W₂ → W₃` be isogenies of elliptic curves over a field `F`
(`WeierstrassCurve.Isogeny`), encoded by points of `W₂` over `F(W₁)` and of `W₃` over `F(W₂)`.
The composite `ψ ∘ φ` is encoded by the image of the point of `ψ` under the pullback
`φ^* : F(W₂) → F(W₁)` (`WeierstrassCurve.Isogeny.comp`), and is `0` when `φ = 0`.

That this point satisfies the pole condition rests on the behaviour of the valuation at the origin
under `φ^*`: there is `e ≥ 1` with `v_{O₁}(φ^* h) = v_{O₂}(h)^e` for every `h ∈ F(W₂)`
(`WeierstrassCurve.Isogeny.exists_valuationAtInfinity_pullback`).

## Proof

Let `(f, g)` be the point of `φ`, with `v_{O₁}(f) = exp k`, `k > 0`. From the equation
`g (g + a₁ f + a₃) = f³ + a₂ f² + a₄ f + a₆`, whose right side has valuation `exp (3k)`, one gets
`v_{O₁}(g)² = exp (3k)`, so `k = 2e` and `v_{O₁}(g) = exp (3e)` for some integer `e ≥ 1`. For
`p(x) + q(x) y` in the coordinate ring of `W₂`, the valuations of `p(f)` and `q(f) g` are
`exp (2e deg p)` and `exp (2e deg q + 3e)`, which differ, so `v_{O₁}(p(f) + q(f) g)` is their
maximum, the `e`-th power of `v_{O₂}(p(x) + q(x) y) = max (exp (2 deg p), exp (2 deg q + 3))`
(`WeierstrassCurve.Isogeny.valuationAtInfinity_smul_basis`). Both sides are multiplicative, so the
equality extends to the function field.
-/

@[expose] public noncomputable section

namespace WeierstrassCurve

open Polynomial

variable {F : Type*} [Field F]

-- Use the decidable equality on function fields that `MulGood` and `genericPoint` are stated
-- with, rather than the one `FractionRing.instDecidableEq` derives from `DecidableEq F`.
attribute [local instance high] Affine.instDecidableEqFunctionField

namespace Isogeny

variable {W₁ W₂ W₃ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]

/-- `φ^*` sends `x` to the `x`-coordinate of the point of `φ`. -/
theorem pullback_genericX (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0) :
    φ.pullback hφ (Affine.genericX W₂ F) = φ.point.xc := by
  rw [Affine.genericX, pullback_algebraMap, coordinateRingEval_mk, eval₂_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]

/-- `φ^*` sends `y` to the `y`-coordinate of the point of `φ`. -/
theorem pullback_genericY (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0) :
    φ.pullback hφ (Affine.genericY W₂ F) = φ.point.yc := by
  rw [Affine.genericY, pullback_algebraMap, coordinateRingEval_mk, eval₂_X]

private theorem valuationAtInfinity_algebraMap_le_one (W : WeierstrassCurve F) (c : F) :
    W.valuationAtInfinity (algebraMap F (Affine.baseChange W F).FunctionField c) ≤ 1 := by
  by_cases hc : c = 0
  · have h0 : W.valuationAtInfinity (0 : W.toAffine.FunctionField) = 0 := Valuation.map_zero _
    rw [hc, map_zero]
    exact h0.le.trans zero_le_one
  · exact (W.valuationAtInfinity_algebraMap_constant hc).le

/-- If the `x`-coordinate `f` of the point of an isogeny has valuation `exp k` at the origin with
`k > 0`, then `p(f)` has valuation `exp (k · deg p)` for every nonzero `p ∈ F[X]`. -/
private theorem valuationAtInfinity_aeval_xc (φ : Isogeny W₁ W₂) {k : ℤ} {p : F[X]}
    (hk : W₁.valuationAtInfinity φ.point.xc = WithZero.exp k) (hk0 : 0 < k) (hp : p ≠ 0) :
    W₁.valuationAtInfinity (aeval φ.point.xc p) = WithZero.exp (p.natDegree * k) := by
  have hpos : 1 < W₁.valuationAtInfinity φ.point.xc := by
    rw [hk]
    exact WithZero.one_lt_exp_iff.mpr hk0
  have h := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := W₁.valuationAtInfinity) φ.point.xc hpos hp
  rwa [hk, ← WithZero.exp_nsmul, nsmul_eq_mul] at h

/-- If the `x`-coordinate `f` of the point `(f, g)` of a nonzero isogeny has valuation `exp k` at
the origin, then `g` has valuation `exp (3k / 2)`: `v(g)² = exp (3k)`. -/
private theorem valuationAtInfinity_yc_sq (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0) {k : ℤ}
    (hk : W₁.valuationAtInfinity φ.point.xc = WithZero.exp k) (hk0 : 0 < k) :
    W₁.valuationAtInfinity φ.point.yc ^ 2 = WithZero.exp (3 * k) := by
  let V : Valuation (Affine.baseChange W₁ F).FunctionField (WithZero (Multiplicative ℤ)) :=
    W₁.valuationAtInfinity
  change V φ.point.xc = _ at hk
  change V φ.point.yc ^ 2 = _
  have heq := (Affine.equation_iff _ _).mp
    (Affine.Point.nonsingular_xc_yc (point_ne_zero hφ)).left
  have hc : ∀ c : F, V (algebraMap F _ c) ≤ 1 := valuationAtInfinity_algebraMap_le_one W₁
  have hexp : (1 : WithZero (Multiplicative ℤ)) < WithZero.exp k := WithZero.one_lt_exp_iff.mpr hk0
  -- the right side of the equation
  have hP : (X ^ 3 + C W₂.a₂ * X ^ 2 + C W₂.a₄ * X + C W₂.a₆ : F[X]).natDegree = 3 := by
    compute_degree!
  have hP0 : (X ^ 3 + C W₂.a₂ * X ^ 2 + C W₂.a₄ * X + C W₂.a₆ : F[X]) ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hP
    exact absurd hP (by norm_num)
  have hvR : V (aeval φ.point.xc _) = _ := valuationAtInfinity_aeval_xc φ hk hk0 hP0
  rw [hP] at hvR
  have hR : aeval φ.point.xc (X ^ 3 + C W₂.a₂ * X ^ 2 + C W₂.a₄ * X + C W₂.a₆) =
      φ.point.xc ^ 3 + (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).a₂ *
        φ.point.xc ^ 2 + (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).a₄ *
        φ.point.xc + (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).a₆ := by
    rw [aeval_def]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    rfl
  -- the left side of the equation
  set B := (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).a₁ * φ.point.xc +
    (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).a₃ with hB
  have hL : φ.point.yc * (φ.point.yc + B) = φ.point.xc ^ 3 +
      (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).a₂ * φ.point.xc ^ 2 +
      (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).a₄ * φ.point.xc +
      (Affine.baseChange W₂ (Affine.baseChange W₁ F).FunctionField).a₆ := by
    rw [hB, ← heq]
    ring
  have hvL : V φ.point.yc * V (φ.point.yc + B) = WithZero.exp (3 * k) := by
    rw [← Valuation.map_mul, hL, ← hR, hvR]
    norm_num
  have hvB : V B ≤ WithZero.exp k := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, hk]
      exact mul_le_of_le_one_left' (hc W₂.a₁)
    · exact (hc W₂.a₃).trans hexp.le
  have hlt : WithZero.exp k < V φ.point.yc := by
    by_contra hle
    push Not at hle
    have h1 : V (φ.point.yc + B) ≤ WithZero.exp k :=
      (Valuation.map_add _ _ _).trans (max_le hle hvB)
    have h2 := mul_le_mul' hle h1
    rw [hvL, ← WithZero.exp_add, WithZero.exp_le_exp] at h2
    omega
  rw [Valuation.map_add_eq_of_lt_left _ (hvB.trans_lt hlt)] at hvL
  rw [sq, hvL]

private theorem max_exp_pow (a b : ℤ) (e : ℕ) :
    max (WithZero.exp a) (WithZero.exp b) ^ e =
      max (WithZero.exp (e * a)) (WithZero.exp (e * b)) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (WithZero.exp_le_exp.mpr h), max_eq_right (WithZero.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg e))), ← WithZero.exp_nsmul, nsmul_eq_mul]
  · rw [max_eq_left (WithZero.exp_le_exp.mpr h), max_eq_left (WithZero.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg e))), ← WithZero.exp_nsmul, nsmul_eq_mul]

/-- **The pullback of the valuation at the origin.** For a nonzero isogeny `φ : W₁ → W₂` of
elliptic curves over a field `F`, there is an integer `e ≥ 1` such that
`v_{O₁}(φ^* h) = v_{O₂}(h)^e` for every function `h` on `W₂`, where `v_{Oᵢ}` is the valuation at the
point at infinity of `Wᵢ` (`WeierstrassCurve.valuationAtInfinity`). In particular `φ^*` sends
functions with a pole at `O₂` to functions with a pole at `O₁`. -/
theorem exists_valuationAtInfinity_pullback (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ ∀ h, W₁.valuationAtInfinity (φ.pullback hφ h) =
      W₂.valuationAtInfinity h ^ e := by
  let V : Valuation (Affine.baseChange W₁ F).FunctionField (WithZero (Multiplicative ℤ)) :=
    W₁.valuationAtInfinity
  have hf : 1 < V φ.point.xc := one_lt_valuationAtInfinity_xc hφ
  have hf0 : V φ.point.xc ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf)
  set k := (V φ.point.xc).log with hkdef
  have hk : V φ.point.xc = WithZero.exp k := (WithZero.exp_log hf0).symm
  have hk0 : 0 < k := by
    have h1 := hf
    rwa [hk, WithZero.one_lt_exp_iff] at h1
  have hy : V φ.point.yc ^ 2 = WithZero.exp (3 * k) := valuationAtInfinity_yc_sq φ hφ hk hk0
  have hg0 : V φ.point.yc ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hy
    exact WithZero.exp_ne_zero hy.symm
  set j := (V φ.point.yc).log with hjdef
  have hj : V φ.point.yc = WithZero.exp j := (WithZero.exp_log hg0).symm
  have h2j : 2 * j = 3 * k := by
    rw [hj, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hy
    exact_mod_cast hy
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = j - k := ⟨(j - k).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hke : k = 2 * e := by omega
  have hje : j = 3 * e := by omega
  have he0 : 0 < e := by omega
  -- the coordinate ring
  have hvp : ∀ p : F[X], p ≠ 0 → V (aeval φ.point.xc p) =
      WithZero.exp (e * ((p.natDegree : ℤ) * 2)) := fun p hp => by
    have h : V (aeval φ.point.xc p) = _ := valuationAtInfinity_aeval_xc φ hk hk0 hp
    rw [h, hke]
    congr 1
    ring
  have hvq : ∀ q : F[X], q ≠ 0 → V (aeval φ.point.xc q * φ.point.yc) =
      WithZero.exp (e * ((q.natDegree : ℤ) * 2 + 3)) := fun q hq => by
    rw [Valuation.map_mul, hvp q hq, hj, ← WithZero.exp_add, hje]
    congr 1
    ring
  let V₂ : Valuation (Affine.baseChange W₂ F).FunctionField (WithZero (Multiplicative ℤ)) :=
    W₂.valuationAtInfinity
  have hcr : ∀ a : (Affine.baseChange W₂ F).CoordinateRing,
      V (φ.pullback hφ (algebraMap _ _ a)) = V₂ (algebraMap _ _ a) ^ e := by
    intro a
    obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq a
    rw [pullback_algebraMap, coordinateRingEval_smul_basis]
    have hW : V₂ (algebraMap _ _ (p • (1 : (Affine.baseChange W₂ F).CoordinateRing) +
        q • Affine.CoordinateRing.mk (Affine.baseChange W₂ F) X)) = _ :=
      valuationAtInfinity_smul_basis W₂ p q
    refine Eq.trans ?_ (congrArg (· ^ e) hW).symm
    by_cases hp : p = 0 <;> by_cases hq : q = 0
    · simp [hp, hq, he0.ne']
    · rw [hp, map_zero, zero_add, hvq q hq]
      simp only [hq, ↓reduceIte]
      rw [max_eq_right zero_le, ← WithZero.exp_nsmul, nsmul_eq_mul]
    · rw [hq, map_zero, zero_mul, add_zero, hvp p hp]
      simp only [hp, ↓reduceIte]
      rw [max_eq_left zero_le, ← WithZero.exp_nsmul, nsmul_eq_mul]
    · have hne : V (aeval φ.point.xc p) ≠ V (aeval φ.point.xc q * φ.point.yc) := by
        rw [hvp p hp, hvq q hq, Ne, WithZero.exp_inj]
        intro h
        have : (p.natDegree : ℤ) * 2 = q.natDegree * 2 + 3 :=
          Int.eq_of_mul_eq_mul_left (by exact_mod_cast he0.ne') h
        omega
      rw [Valuation.map_add_of_distinct_val _ hne, hvp p hp, hvq q hq]
      simp only [hp, hq, ↓reduceIte]
      rw [max_exp_pow]
  refine ⟨e, he0, fun h => ?_⟩
  change V _ = V₂ h ^ e
  obtain ⟨a, b, -, rfl⟩ :=
    IsFractionRing.div_surjective (A := (Affine.baseChange W₂ F).CoordinateRing) h
  rw [map_div₀, Valuation.map_div, Valuation.map_div, hcr, hcr, div_pow]

/-- The point of the composite `ψ ∘ φ` of isogenies with `φ ≠ 0`: the image of the point of `ψ`
under `φ^*`. It satisfies the pole condition by `exists_valuationAtInfinity_pullback`. -/
def compOfNeZero (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) (hφ : φ ≠ 0) : Isogeny W₁ W₃ :=
  ⟨Affine.Point.map (φ.pullback hφ) ψ.point, by
    obtain ⟨e, he, hv⟩ := exists_valuationAtInfinity_pullback φ hφ
    rcases ψ.isIsogeny with h0 | hpole
    · left
      rw [h0, Affine.Point.map_zero]
    · right
      rw [Affine.Point.xc_map, hv]
      exact one_lt_pow' hpole he.ne'⟩

open scoped Classical in
/-- **Composition of isogenies.** For isogenies `φ : W₁ → W₂` and `ψ : W₂ → W₃` of elliptic
curves over a field `F`, the isogeny `ψ ∘ φ : W₁ → W₃` encoded by the point
`Point.map φ^* P_ψ` of `W₃` over `F(W₁)`, the image of the point `P_ψ` of `W₃` over `F(W₂)` that
encodes `ψ` under the pullback `φ^* : F(W₂) → F(W₁)`; it is `0` when `φ = 0`. -/
def comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) : Isogeny W₁ W₃ :=
  if hφ : φ = 0 then 0 else compOfNeZero ψ φ hφ

theorem comp_point (ψ : Isogeny W₂ W₃) {φ : Isogeny W₁ W₂} (hφ : φ ≠ 0) :
    (ψ.comp φ).point = Affine.Point.map (φ.pullback hφ) ψ.point := by
  unfold comp
  simp only [hφ, ↓reduceDIte]
  rfl

@[simp]
theorem comp_zero (ψ : Isogeny W₂ W₃) : ψ.comp (0 : Isogeny W₁ W₂) = 0 := by
  unfold comp
  simp

@[simp]
theorem zero_comp (φ : Isogeny W₁ W₂) : (0 : Isogeny W₂ W₃).comp φ = 0 := by
  by_cases hφ : φ = 0
  · rw [hφ, comp_zero]
  · exact ext (by rw [comp_point _ hφ, zero_point, Affine.Point.map_zero, zero_point])

/-- **The identity is a left unit.** -/
theorem id_comp (φ : Isogeny W₁ W₂) : (id W₂).comp φ = φ := by
  by_cases hφ : φ = 0
  · rw [hφ, comp_zero]
  · exact ext (by rw [comp_point _ hφ, id_point, map_pullback_genericPoint])

/-- **The identity is a right unit.** -/
theorem comp_id (φ : Isogeny W₁ W₂) : φ.comp (id W₁) = φ := by
  refine ext ?_
  rw [comp_point _ (id_ne_zero W₁), pullback_id]
  cases φ.point with
  | zero => rfl
  | some x y h => rfl

end Isogeny

end WeierstrassCurve
