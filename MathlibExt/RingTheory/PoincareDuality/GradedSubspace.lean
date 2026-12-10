/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Lefschetz

/-!
# Hard Lefschetz and Hodge–Riemann for graded subspaces

Following K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*,
Ann. of Math. 188 (2018), Definition 7.9 and Lemma 7.11 (numbered as in arXiv:1511.02888), a
family of subspaces `V q ⊆ R`
*satisfies `HL(ℓ)`* if every Hodge–Riemann pairing `Q^q`, `2 q ≤ r`, is nondegenerate on `V q`,
and *satisfies `HR(ℓ)`* if moreover the positive index of `Q^q` on `V q` is
`∑_{i ≤ q} (-1)^i dim V (q - i)` (`SatisfiesHardLefschetz`, `SatisfiesHodgeRiemann`; for a
nondegenerate form this is AHK's signature condition). We prove:

* `satisfiesHodgeRiemann_iff`, `satisfiesHardLefschetz_iff`: for a Poincaré duality algebra the
  family `A` itself satisfies `HR(ℓ)` (resp. `HL(ℓ)`) if and only if `HodgeRiemann A r deg ℓ`
  (resp. `HardLefschetz A r ℓ`);
* `SatisfiesHodgeRiemann.sup`, `SatisfiesHodgeRiemann.biSup`: a finite sum of families that
  satisfy `HR(ℓ)` and are pairwise orthogonal for every `Q^q` satisfies `HR(ℓ)` (AHK Lemma 7.11
  (2); orthogonality and nondegeneracy force the sum to be direct); likewise for `HL(ℓ)`
  (AHK Lemma 7.11 (1));
* `hodgeRiemannPairing_eq_zero_of_deg_mul_eq_zero`: if `deg (V₁ (r - q) · V₂ q) = 0` for all
  `q ≤ r` and `ℓ V₁ ⊆ V₁`, then `V₁` and `V₂` are orthogonal for every `Q^q` (AHK
  Lemma 7.11 (3));
* `satisfiesHodgeRiemann_map_iff`: transport along a linear map `e : S → R` from a Poincaré
  duality algebra `S` of dimension `s` with `r = s + 2 c`, which shifts degrees by `c`
  (`V (q + c) = e (T q)`), intertwines `ℓ_S` with `ℓ`, and satisfies
  `deg (e a · e b) = σ deg_S (a b)` with `(-1)^c σ = 1`: then `V` satisfies `HR(ℓ)` if and only if
  `S` satisfies `HR(ℓ_S)`. The cases used in practice are `c = 0`, `σ = 1` and `c = 1`, `σ = -1`.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open Module Finset LinearMap SubspaceSignature

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- A graded family of subspaces `V q ⊆ R` satisfies `HL(ℓ)` (AHK Definition 7.9 (1)) if for every
`q` with `2 q ≤ r` the Hodge–Riemann pairing `Q^q` is nondegenerate on `V q`. -/
def SatisfiesHardLefschetz (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) (V : ℕ → Submodule ℝ R) : Prop :=
  ∀ q, 2 * q ≤ r → ((hodgeRiemannPairing r deg ℓ q).restrict (V q)).Nondegenerate

/-- A graded family of subspaces `V q ⊆ R` satisfies `HR(ℓ)` (AHK Definition 7.9 (2)) if for every
`q` with `2 q ≤ r` the Hodge–Riemann pairing `Q^q` is nondegenerate on `V q` with positive index
`∑_{i ≤ q} (-1)^i dim V (q - i)`. -/
def SatisfiesHodgeRiemann (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R) (V : ℕ → Submodule ℝ R) : Prop :=
  ∀ q, 2 * q ≤ r → ((hodgeRiemannPairing r deg ℓ q).restrict (V q)).Nondegenerate ∧
    (sigPos ((hodgeRiemannPairing r deg ℓ q).restrict (V q)).toQuadraticMap : ℤ) = altDimSum V q

variable {r : ℕ} {deg : R →ₗ[ℝ] ℝ} {ℓ : R}

/-- `HR(ℓ)` for a graded family implies `HL(ℓ)`. -/
theorem SatisfiesHodgeRiemann.satisfiesHardLefschetz {V : ℕ → Submodule ℝ R}
    (h : SatisfiesHodgeRiemann r deg ℓ V) : SatisfiesHardLefschetz r deg ℓ V :=
  fun q hq => (h q hq).1

/-- For a Poincaré duality algebra and `ℓ ∈ A 1`, the family `A` satisfies `HR(ℓ)` in the sense
of graded subspaces if and only if `HodgeRiemann A r deg ℓ` (AHK Proposition 7.6). -/
theorem satisfiesHodgeRiemann_iff {A : ℕ → Submodule ℝ R} (hA : IsPoincareDualityAlgebra A r deg)
    (hℓ : ℓ ∈ A 1) : SatisfiesHodgeRiemann r deg ℓ A ↔ HodgeRiemann A r deg ℓ := by
  rw [hA.hodgeRiemann_iff_signature hℓ]
  simp only [hodgeRiemannForm_eq_restrict]
  rfl

/-- For a Poincaré duality algebra and `ℓ ∈ A 1`, the family `A` satisfies `HL(ℓ)` in the sense
of graded subspaces if and only if `HardLefschetz A r ℓ` (AHK Proposition 7.5). -/
theorem satisfiesHardLefschetz_iff {A : ℕ → Submodule ℝ R}
    (hA : IsPoincareDualityAlgebra A r deg) (hℓ : ℓ ∈ A 1) :
    SatisfiesHardLefschetz r deg ℓ A ↔ HardLefschetz A r ℓ := by
  rw [hA.hardLefschetz_iff_nondegenerate hℓ]
  simp only [hodgeRiemannForm_eq_restrict]
  rfl

/-- Two subspaces that are orthogonal for a symmetric form nondegenerate on the first one meet
only in `0`. -/
private theorem inf_eq_bot_of_orthogonal {M : Type*} [AddCommGroup M] [Module ℝ M]
    {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) {W₁ W₂ : Submodule ℝ M}
    (hnd : (B.restrict W₁).Nondegenerate) (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    W₁ ⊓ W₂ = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx₁, hx₂⟩
  rw [Submodule.mem_bot]
  refine (nondegenerate_restrict_iff B hB W₁).mp hnd x hx₁ fun y hy => ?_
  rw [hB.eq]
  exact horth y hy x hx₂

private theorem nondegenerate_restrict_bot {M : Type*} [AddCommGroup M] [Module ℝ M]
    (B : LinearMap.BilinForm ℝ M) (hB : B.IsSymm) : (B.restrict ⊥).Nondegenerate :=
  (nondegenerate_restrict_iff B hB ⊥).mpr fun _ hx _ => (Submodule.mem_bot ℝ).mp hx

private theorem sigPos_restrict_bot {M : Type*} [AddCommGroup M] [Module ℝ M]
    (B : LinearMap.BilinForm ℝ M) : sigPos (B.restrict ⊥).toQuadraticMap = 0 :=
  Nat.eq_zero_of_le_zero ((sigPos_le_finrank _).trans (by simp))

private theorem altDimSum_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    {V : ℕ → Submodule ℝ M} {q : ℕ} (h : ∀ p ≤ q, V p = ⊥) : altDimSum V q = 0 :=
  sum_eq_zero fun i _ => by rw [h (q - i) (Nat.sub_le q i), finrank_bot]; simp

/-- The family `V q = 0` satisfies `HR(ℓ)`. -/
theorem satisfiesHodgeRiemann_bot : SatisfiesHodgeRiemann r deg ℓ (fun _ => ⊥) :=
  fun q _ => ⟨nondegenerate_restrict_bot _ (hodgeRiemannPairing_isSymm r deg ℓ q), by
    rw [sigPos_restrict_bot, altDimSum_eq_zero fun _ _ => rfl]; rfl⟩

private theorem altDimSum_sup {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    {V₁ V₂ : ℕ → Submodule ℝ M} {q : ℕ} (hdisj : ∀ p ≤ q, V₁ p ⊓ V₂ p = ⊥) :
    altDimSum (fun p => V₁ p ⊔ V₂ p) q = altDimSum V₁ q + altDimSum V₂ q := by
  unfold altDimSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := Submodule.finrank_sup_add_finrank_inf_eq (V₁ (q - i)) (V₂ (q - i))
  rw [hdisj (q - i) (Nat.sub_le q i), finrank_bot, add_zero] at h
  rw [h]
  push_cast
  ring

/-- **AHK Lemma 7.11 (1).** If `V₁` and `V₂` satisfy `HL(ℓ)` and are orthogonal for every `Q^q`,
`2 q ≤ r`, then `V₁ ⊕ V₂` satisfies `HL(ℓ)`. -/
theorem SatisfiesHardLefschetz.sup {V₁ V₂ : ℕ → Submodule ℝ R}
    (h₁ : SatisfiesHardLefschetz r deg ℓ V₁) (h₂ : SatisfiesHardLefschetz r deg ℓ V₂)
    (horth : ∀ q, 2 * q ≤ r → ∀ x ∈ V₁ q, ∀ y ∈ V₂ q, hodgeRiemannPairing r deg ℓ q x y = 0) :
    SatisfiesHardLefschetz r deg ℓ (fun q => V₁ q ⊔ V₂ q) := fun q hq =>
  (nondegenerate_restrict_sup_iff _ (hodgeRiemannPairing_isSymm r deg ℓ q) (horth q hq)).mpr
    ⟨h₁ q hq, h₂ q hq⟩

/-- **AHK Lemma 7.11 (2).** If `V₁` and `V₂` satisfy `HR(ℓ)` and are orthogonal for every `Q^q`,
`2 q ≤ r`, then `V₁ ⊕ V₂` satisfies `HR(ℓ)`. (The sum is direct in degrees `2 q ≤ r`, by
nondegeneracy.) -/
theorem SatisfiesHodgeRiemann.sup [FiniteDimensional ℝ R] {V₁ V₂ : ℕ → Submodule ℝ R}
    (h₁ : SatisfiesHodgeRiemann r deg ℓ V₁) (h₂ : SatisfiesHodgeRiemann r deg ℓ V₂)
    (horth : ∀ q, 2 * q ≤ r → ∀ x ∈ V₁ q, ∀ y ∈ V₂ q, hodgeRiemannPairing r deg ℓ q x y = 0) :
    SatisfiesHodgeRiemann r deg ℓ (fun q => V₁ q ⊔ V₂ q) := by
  intro q hq
  have hsymm := hodgeRiemannPairing_isSymm r deg ℓ
  have hdisj : ∀ p, 2 * p ≤ r → V₁ p ⊓ V₂ p = ⊥ := fun p hp =>
    inf_eq_bot_of_orthogonal (hsymm p) (h₁ p hp).1 (horth p hp)
  refine ⟨(nondegenerate_restrict_sup_iff _ (hsymm q) (horth q hq)).mpr ⟨(h₁ q hq).1, (h₂ q hq).1⟩,
    ?_⟩
  rw [sigPos_restrict_sup _ (hsymm q) (hdisj q hq) (horth q hq),
    altDimSum_sup fun p hp => hdisj p (by omega)]
  push_cast
  rw [(h₁ q hq).2, (h₂ q hq).2]

/-- **AHK Lemma 7.11 (2), finite sums.** If the families `V i`, `i ∈ s`, satisfy `HR(ℓ)` and are
pairwise orthogonal for every `Q^q`, `2 q ≤ r`, then `⨆ i ∈ s, V i` satisfies `HR(ℓ)`. -/
theorem SatisfiesHodgeRiemann.biSup [FiniteDimensional ℝ R] {ι : Type*}
    (s : Finset ι) {V : ι → ℕ → Submodule ℝ R}
    (h : ∀ i ∈ s, SatisfiesHodgeRiemann r deg ℓ (V i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ q, 2 * q ≤ r → ∀ x ∈ V i q, ∀ y ∈ V j q,
      hodgeRiemannPairing r deg ℓ q x y = 0) :
    SatisfiesHodgeRiemann r deg ℓ (fun q => ⨆ i ∈ s, V i q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    exact satisfiesHodgeRiemann_bot
  | insert a s ha ih =>
    simp only [Finset.iSup_insert]
    refine SatisfiesHodgeRiemann.sup (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi))
        fun i hi j hj => horth i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) ?_
    intro q hq x hx y hy
    have hle : (⨆ i ∈ s, V i q) ≤ LinearMap.ker (hodgeRiemannPairing r deg ℓ q x) :=
      iSup₂_le fun i hi z hz => horth a (mem_insert_self _ _) i (mem_insert_of_mem hi)
        (fun hai => ha (hai ▸ hi)) q hq x hx z hz
    exact hle hy

/-- **AHK Lemma 7.11 (3).** If `ℓ V₁ ⊆ V₁` (in the sense `ℓ V₁ q ⊆ V₁ (q + 1)`) and
`deg (x y) = 0` for `x ∈ V₁ (r - q)`, `y ∈ V₂ q`, `q ≤ r`, then `V₁` and `V₂` are orthogonal for
every Hodge–Riemann pairing `Q^q`, `2 q ≤ r`. -/
theorem hodgeRiemannPairing_eq_zero_of_deg_mul_eq_zero {V₁ V₂ : ℕ → Submodule ℝ R}
    (hℓV : ∀ q, ∀ x ∈ V₁ q, ℓ * x ∈ V₁ (q + 1))
    (hpd : ∀ q ≤ r, ∀ x ∈ V₁ (r - q), ∀ y ∈ V₂ q, deg (x * y) = 0) :
    ∀ q, 2 * q ≤ r → ∀ x ∈ V₁ q, ∀ y ∈ V₂ q, hodgeRiemannPairing r deg ℓ q x y = 0 := by
  have hpow : ∀ k q, ∀ x ∈ V₁ q, ℓ ^ k * x ∈ V₁ (q + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro q x hx
      rw [pow_succ', mul_assoc, ← add_assoc]
      exact hℓV _ _ (ih q x hx)
  intro q hq x hx y hy
  have hx' := hpow (r - 2 * q) q x hx
  rw [show q + (r - 2 * q) = r - q by omega] at hx'
  rw [hodgeRiemannPairing_apply, show x * (ℓ ^ (r - 2 * q) * y) = ℓ ^ (r - 2 * q) * x * y by ring,
    hpd q (by omega) _ hx' y hy, mul_zero]

section Transport

variable {S : Type*} [CommRing S] [Algebra ℝ S] {T : ℕ → Submodule ℝ S} {s : ℕ}
  {degS : S →ₗ[ℝ] ℝ} {ℓS : S}

/-- Comparison of Hodge–Riemann pairings along a degree-shifting linear map `e : S → R`. -/
theorem hodgeRiemannPairing_map (hS : IsPoincareDualityAlgebra T s degS) (hℓS : ℓS ∈ T 1)
    {c : ℕ} (hr : r = s + 2 * c) (σ : ℝ) (e : S →ₗ[ℝ] R) (he : ∀ a, e (ℓS * a) = ℓ * e a)
    (hdeg : ∀ p q, p + q = s → ∀ a ∈ T p, ∀ b ∈ T q, deg (e a * e b) = σ * degS (a * b))
    {q : ℕ} (hq : 2 * q ≤ s) {a b : S} (ha : a ∈ T q) (hb : b ∈ T q) :
    hodgeRiemannPairing r deg ℓ (q + c) (e a) (e b) =
      (-1 : ℝ) ^ c * σ * hodgeRiemannPairing s degS ℓS q a b := by
  have hek : ∀ k (a : S), e (ℓS ^ k * a) = ℓ ^ k * e a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a
      rw [pow_succ', mul_assoc, he, ih, ← mul_assoc, ← pow_succ']
  rw [hodgeRiemannPairing_apply, hodgeRiemannPairing_apply, show r - 2 * (q + c) = s - 2 * q by
    omega, ← hek, hdeg q (s - q) (by omega) a ha _ (hS.lefschetz_mem hℓS hq hb)]
  ring

/-- **Transport of `HR` along a degree-shifting map.** Let `S` be a Poincaré duality algebra of
dimension `s` with `ℓ_S ∈ T 1`, let `r = s + 2 c`, and let `e : S → R` be a linear map with
`e (ℓ_S a) = ℓ e a`, `deg (e a · e b) = σ deg_S (a b)` for `a ∈ T p`, `b ∈ T q`, `p + q = s`,
where `(-1)^c σ = 1`, and injective on each `T q`. If `V (q + c) = e (T q)` for all `q` and
`V q = 0` for `q < c`, then `V` satisfies `HR(ℓ)` if and only if `S` satisfies `HR(ℓ_S)`. -/
theorem satisfiesHodgeRiemann_map_iff (hS : IsPoincareDualityAlgebra T s degS) (hℓS : ℓS ∈ T 1)
    {c : ℕ} (hr : r = s + 2 * c) (σ : ℝ) (hσ : (-1 : ℝ) ^ c * σ = 1) (e : S →ₗ[ℝ] R)
    (he : ∀ a, e (ℓS * a) = ℓ * e a)
    (hdeg : ∀ p q, p + q = s → ∀ a ∈ T p, ∀ b ∈ T q, deg (e a * e b) = σ * degS (a * b))
    (hinj : ∀ q, Set.InjOn e (T q)) {V : ℕ → Submodule ℝ R} (hV : ∀ q, V (q + c) = (T q).map e)
    (hV0 : ∀ q < c, V q = ⊥) :
    SatisfiesHodgeRiemann r deg ℓ V ↔ HodgeRiemann T s degS ℓS := by
  rw [← satisfiesHodgeRiemann_iff hS hℓS]
  have key : ∀ q, 2 * q ≤ s →
      ((((hodgeRiemannPairing r deg ℓ (q + c)).restrict (V (q + c))).Nondegenerate ↔
        ((hodgeRiemannPairing s degS ℓS q).restrict (T q)).Nondegenerate) ∧
      sigPos ((hodgeRiemannPairing r deg ℓ (q + c)).restrict (V (q + c))).toQuadraticMap =
        sigPos ((hodgeRiemannPairing s degS ℓS q).restrict (T q)).toQuadraticMap) := by
    intro q hq
    rw [hV q]
    have hrel : ∀ x ∈ T q, ∀ y ∈ T q, hodgeRiemannPairing r deg ℓ (q + c) (e x) (e y) =
        hodgeRiemannPairing s degS ℓS q x y := fun x hx y hy => by
      rw [hodgeRiemannPairing_map hS hℓS hr σ e he hdeg hq hx hy, hσ, one_mul]
    exact ⟨nondegenerate_restrict_map_iff _ _ e (hinj q) hrel,
      sigPos_restrict_map _ _ e (hinj q) hrel⟩
  have halt : ∀ q, altDimSum V (q + c) = altDimSum T q := by
    intro q
    unfold altDimSum
    rw [show q + c + 1 = (q + 1) + c by omega, Finset.sum_range_add]
    have h2 : ∑ j ∈ range c, (-1 : ℤ) ^ (q + 1 + j) *
        (finrank ℝ (V (q + c - (q + 1 + j))) : ℤ) = 0 :=
      sum_eq_zero fun j hj => by
        rw [Finset.mem_range] at hj
        rw [hV0 _ (by omega), finrank_bot]
        simp
    rw [h2, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show q + c - i = (q - i) + c by omega, hV, ← (mapEquiv e (hinj _)).finrank_eq]
  constructor
  · intro h q hq
    obtain ⟨h1, h2⟩ := h (q + c) (by omega)
    rw [(key q hq).1] at h1
    rw [(key q hq).2, halt] at h2
    exact ⟨h1, h2⟩
  · intro h p hp
    by_cases hpc : p < c
    · rw [altDimSum_eq_zero fun i hi => hV0 i (by omega), hV0 p hpc]
      exact ⟨nondegenerate_restrict_bot _ (hodgeRiemannPairing_isSymm r deg ℓ p), by
        rw [sigPos_restrict_bot]; rfl⟩
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + c := ⟨p - c, by omega⟩
      have hq : 2 * q ≤ s := by omega
      obtain ⟨h1, h2⟩ := h q hq
      rw [(key q hq).1, (key q hq).2, halt]
      exact ⟨h1, h2⟩

end Transport

end MathlibExt.RingTheory.PoincareDuality
