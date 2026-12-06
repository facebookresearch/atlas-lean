/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetModularForm
public import MathlibExt.NumberTheory.ModularForms.GammaH
public import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma1
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon

/-!
# The Hecke operator `T_p` on modular forms of type `(k, ε)`

For a prime `p` not dividing `N`, the double coset operator of `(1 0; 0 p)` on modular forms of
weight `k` on `Γ₁(N)` (`ModularForm.heckeTGamma1`) sends a modular form of type `(k, ε)` on `Γ₀(N)`
to one of type `(k, ε)` (`ModularForm.HasNebentypus.heckeTGamma1`). On such a form it acts on
`q`-expansions by Deligne–Serre's formula (1.6.1) (`ModularForm.qCoeff_heckeTGamma1`).
-/

@[expose] public section

open CongruenceSubgroup UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups ModularForm Pointwise

namespace CongruenceSubgroup

variable {N p : ℕ}

-- Conjugation by `Γ₀(N)` preserves `Δ_p`: for `γ ∈ Γ₀(N)` and `β ∈ Δ_p`, `γ⁻¹ β γ ∈ Δ_p`.
theorem conj_mem_heckeSetGamma1 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    {β : Matrix (Fin 2) (Fin 2) ℤ} (hβ : β ∈ heckeSetGamma1 N p) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * β * (γ : Matrix (Fin 2) (Fin 2) ℤ) ∈
      heckeSetGamma1 N p := by
  obtain ⟨hdet, h00, h10, h11⟩ := (mem_heckeSetGamma1 (N := N) (p := p)).1 hβ
  have hc : ((γ 1 0 : ℤ) : ZMod N) = 0 := (Gamma0_mem).1 hγ
  have hdγ : ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod N) (Matrix.SpecialLinearGroup.det_coe γ)
    rw [Matrix.det_fin_two] at this
    push_cast at this
    rw [hc, mul_zero, sub_zero] at this
    exact this
  refine (mem_heckeSetGamma1 (N := N) (p := p)).2 ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe,
      hdet, one_mul, mul_one]
  all_goals
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    rw [hc, h00, h10, h11]
  · linear_combination hdγ
  · ring
  · linear_combination (p : ZMod N) * hdγ

end CongruenceSubgroup

namespace ModularForm

variable {N p : ℕ} {k : ℤ}

-- The type condition in terms of the slash action: `f ∣[k] γ = ε(d) f` for `γ ∈ Γ₀(N)`.
theorem hasNebentypus_iff_slash {ε : DirichletCharacter ℂ N}
    {f : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k} :
    HasNebentypus ε f ↔ ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N →
      ⇑f ∣[k] (SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) = ε ((γ 1 1 : ℤ) : ZMod N) • ⇑f := by
  have hden : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ =
        ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) := fun γ τ => ModularGroup.denom_apply γ τ
  have hslash : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (⇑f ∣[k] (SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ)) τ =
        f (γ • τ) * (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (-k) := by
    intro γ τ
    rw [← hden, ← ModularForm.SL_slash_apply, ModularForm.SL_slash]
    rfl
  constructor
  · intro h γ hγ
    funext τ
    have hne : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      rw [← hden]; exact denom_ne_zero _ τ
    rw [hslash, h γ hγ τ, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg]
    field_simp
  · intro h γ hγ τ
    have hne : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
      rw [← hden]; exact denom_ne_zero _ τ
    have := congrFun (h γ hγ) τ
    rw [hslash, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg] at this
    field_simp at this
    rw [this]
    ring

-- The same for the images in `GL₂(ℝ)`, from main's `conj_mem_Gamma1_of_mem_Gamma0`: for
-- `γ ∈ Γ₀(N)` with image `g`, `x ∈ Γ₁(N)` if and only if `g x g⁻¹ ∈ Γ₁(N)`.
theorem conj_mem_map_Gamma1_iff {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (x : GL (Fin 2) ℝ) :
    SpecialLinearGroup.mapGL ℝ γ * x * (SpecialLinearGroup.mapGL ℝ γ)⁻¹ ∈
        (Gamma1 N).map (SpecialLinearGroup.mapGL ℝ) ↔
      x ∈ (Gamma1 N).map (SpecialLinearGroup.mapGL ℝ) := by
  constructor
  · rintro ⟨δ, hδ, hδx⟩
    refine ⟨γ⁻¹ * δ * γ, by
      simpa using CongruenceSubgroup.conj_mem_Gamma1_of_mem_Gamma0
        (⟨γ⁻¹, inv_mem hγ⟩ : Gamma0 N) hδ, ?_⟩
    rw [map_mul, map_mul, map_inv, hδx]
    group
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨γ * δ * γ⁻¹,
      CongruenceSubgroup.conj_mem_Gamma1_of_mem_Gamma0 (⟨γ, hγ⟩ : Gamma0 N) hδ, ?_⟩
    rw [map_mul, map_mul, map_inv]

-- The image of `Δ_p` in `GL₂(ℝ)` is stable under conjugation by `Γ₀(N)`.
theorem conj_mem_heckeImage_iff {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (x : GL (Fin 2) ℝ) :
    SpecialLinearGroup.mapGL ℝ γ * x * (SpecialLinearGroup.mapGL ℝ γ)⁻¹ ∈
        {x : GL (Fin 2) ℝ | ∃ y ∈ heckeSetGamma1 N p,
          (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ)} ↔
      x ∈ {x : GL (Fin 2) ℝ | ∃ y ∈ heckeSetGamma1 N p,
          (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ)} := by
  have key : ∀ {γ : SL(2, ℤ)}, γ ∈ Gamma0 N → ∀ {x : GL (Fin 2) ℝ},
      (∃ y ∈ heckeSetGamma1 N p, (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ)) →
      ∃ y ∈ heckeSetGamma1 N p,
        (((SpecialLinearGroup.mapGL ℝ γ)⁻¹ * x * SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ) := by
    rintro γ hγ x ⟨y, hy, hxy⟩
    refine ⟨_, conj_mem_heckeSetGamma1 hγ hy, ?_⟩
    rw [← map_inv, Units.val_mul, Units.val_mul, hxy, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.map_apply_coe]
    change _ = ((γ⁻¹ : SL(2, ℤ)) * y * (γ : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom ℝ)
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  constructor
  · intro h
    have := key hγ h
    simpa [mul_assoc] using this
  · intro h
    have := key (inv_mem hγ) h
    simpa [mul_assoc] using this

-- For `γ ∈ Γ₀(N)` with image `g`, `x ∈ Γ₁(N) (g⁻¹ a g)` if and only if `g x g⁻¹ ∈ Γ₁(N) a`.
theorem mem_mul_conj_iff {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (a x : GL (Fin 2) ℝ) :
    x ∈ (((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) :
        Set (GL (Fin 2) ℝ)) *
        {(SpecialLinearGroup.mapGL ℝ γ)⁻¹ * a * SpecialLinearGroup.mapGL ℝ γ} ↔
      SpecialLinearGroup.mapGL ℝ γ * x * (SpecialLinearGroup.mapGL ℝ γ)⁻¹ ∈
        (((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) :
          Set (GL (Fin 2) ℝ)) * {a} := by
  set g : GL (Fin 2) ℝ := SpecialLinearGroup.mapGL ℝ γ
  simp only [Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨δ, hδ, b, hb, hx⟩
    rw [hb] at hx
    refine ⟨g * δ * g⁻¹, (conj_mem_map_Gamma1_iff hγ δ).2 hδ, a, rfl, ?_⟩
    rw [← hx]
    group
  · rintro ⟨δ, hδ, b, hb, hx⟩
    rw [hb] at hx
    refine ⟨g⁻¹ * δ * g, (conj_mem_map_Gamma1_iff hγ _).1 (by simpa [g, mul_assoc] using hδ), _,
      rfl, ?_⟩
    calc g⁻¹ * δ * g * (g⁻¹ * a * g) = g⁻¹ * (δ * a) * g := by group
      _ = x := by rw [hx]; group

/-- **The Hecke operator `T_p` on modular forms on `Γ₁(N)`.** For `N ≥ 1` and a prime `p`,
`heckeTGamma1 hp f` is the double coset operator `f ↦ f ∣ [Γ₁(N) (1 0; 0 p) Γ₁(N)]_k`
(`ModularForm.doubleCosetMap` at `(1 0; 0 p)`): for a decomposition `Γ₁(N) (1 0; 0 p) Γ₁(N) =
⊔_{a ∈ t} Γ₁(N) a` into right cosets, it is `∑_{a ∈ t} f ∣[k] a`
(`ModularForm.coe_doubleCosetMap_eq_sum`).

Normalisation: the slash action is Mathlib's, which for `det g > 0` is
`(f ∣[k] g)(τ) = det(g)^(k-1) (cτ + d)^(-k) f(gτ)`; the factor `det(g)^(k-1)` is included. The
definition allows every prime `p`. Deligne–Serre define `T_p` for `p ∤ N` by its `q`-expansion,
formula (1.6.1), and for `p ∣ N` the corresponding operator is `U_p` (1.6.2), not `T_p`. For
`p ∤ N`, `heckeTGamma1` acts on the `q`-expansion of a form of type `(k, ε)` by (1.6.1)
(`ModularForm.qCoeff_heckeTGamma1`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.6, p. 509 ((1.6.1) and (1.6.2)); J. S. Milne, *Modular Functions and Modular
Forms*, v1.31, Lemma 5.30 and its proof, p. 80, for the decomposition into right cosets. -/
noncomputable def heckeTGamma1 [NeZero N] (hp : p.Prime)
    (f : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k) :
    ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k :=
  doubleCosetMap _ (CuspForm.intMatrixToGL _ (CuspForm.det_diag_ne_zero hp)) f

/-- **The Hecke operator `T_p` preserves type `(k, ε)`.** Let `N ≥ 1`, let `p` be a prime not
dividing `N`, let `ε` be a Dirichlet character modulo `N`, and let `f` be a modular form of weight
`k` on `Γ₁(N)` of type `(k, ε)` on `Γ₀(N)`, that is `f ∣[k] γ = ε(d) f` for every
`γ = (a b; c d) ∈ Γ₀(N)` (`ModularForm.HasNebentypus`). Then `T_p f`, the double coset operator
`f ∣ [Γ₁(N) (1 0; 0 p) Γ₁(N)]_k` (`ModularForm.heckeTGamma1`), is again of type `(k, ε)`.

The double coset `Γ₁(N) (1 0; 0 p) Γ₁(N)` is the set `Δ_p` of integral matrices of determinant `p`
congruent to `(1 *; 0 p)` modulo `N` (`CuspForm.doubleCoset_diag_Gamma1_eq`). For `γ ∈ Γ₀(N)`,
conjugation by `γ` preserves `Γ₁(N)` and `Δ_p`, since it preserves the diagonal modulo `N`
(`conj_mem_Gamma1_of_mem_Gamma0`, `CongruenceSubgroup.conj_mem_heckeSetGamma1`). So if the right
cosets `Γ₁(N) a`, `a ∈ t`, decompose `Δ_p`, so do the `Γ₁(N) γ⁻¹ a γ`, and by the independence of
the representatives (`coe_doubleCosetMap_eq_sum`)
$$(T_p f) \mid_k \gamma = \sum_{a \in t} f \mid_k \gamma (\gamma^{-1} a \gamma)
  = \varepsilon(d) \sum_{a \in t} f \mid_k \gamma^{-1} a \gamma = \varepsilon(d)\, T_p f.$$

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §1.6, p. 509. Deligne and Serre define `T_p` on forms of type `(k, ε)` by its
`q`-expansion, formula (1.6.1), and state without proof that the result is again of type `(k, ε)`.
This theorem is the corresponding statement for the double coset operator
`[Γ₁(N) (1 0; 0 p) Γ₁(N)]_k`; with `ModularForm.qCoeff_heckeTGamma1` it gives Deligne–Serre's
statement (`ModularForm.exists_heckeT_of_hasNebentypus`). The proof here is worked out. -/
theorem HasNebentypus.heckeTGamma1 [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    {ε : DirichletCharacter ℂ N} {f : ModularForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k}
    (hf : HasNebentypus ε f) :
    HasNebentypus ε (ModularForm.heckeTGamma1 hp f) := by
  classical
  set α := CuspForm.intMatrixToGL _ (CuspForm.det_diag_ne_zero hp)
  set S : Set (GL (Fin 2) ℝ) :=
    (((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) :
      Set (GL (Fin 2) ℝ)) with hS
  -- a decomposition of `Γ₁(N) α Γ₁(N)` into right cosets, from main's
  -- `exists_finset_mul_singleton_mul_eq_iUnion` with the representatives `α β`
  obtain ⟨s, -, heq, hdisj₀⟩ := Subgroup.IsArithmetic.exists_finset_mul_singleton_mul_eq_iUnion
    ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) α
  obtain ⟨t, ht, hdisj⟩ : ∃ t : Finset (GL (Fin 2) ℝ),
      S * {GeneralLinearGroup.map (Rat.castHom ℝ) α} * S = ⋃ a ∈ t, S * {a} ∧
        ∀ a ∈ t, ∀ a' ∈ t, ((S * {a}) ∩ (S * {a'})).Nonempty → a = a' := by
    refine ⟨s.image (GeneralLinearGroup.map (Rat.castHom ℝ) α * ·), ?_, ?_⟩
    · rw [heq, Finset.set_biUnion_finset_image]
    · simp only [Finset.mem_image]
      rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩ hne
      rw [hdisj₀ β hβ β' hβ' hne]
  have hD := CuspForm.doubleCoset_diag_Gamma1_eq (N := N) hp hpN
  rw [hasNebentypus_iff_slash] at hf ⊢
  intro γ hγ
  set g : GL (Fin 2) ℝ := SpecialLinearGroup.mapGL ℝ γ with hg
  have hinj : Set.InjOn (fun a : GL (Fin 2) ℝ => g⁻¹ * a * g) (t : Set (GL (Fin 2) ℝ)) :=
    fun a _ b _ h => by simpa using h
  have ht' : S * {GeneralLinearGroup.map (Rat.castHom ℝ) α} * S =
      ⋃ a ∈ t.image (fun a => g⁻¹ * a * g), S * {a} := by
    ext x
    simp only [Finset.set_biUnion_finset_image, Set.mem_iUnion₂]
    rw [hD, ← conj_mem_heckeImage_iff hγ x, ← hD, ht, Set.mem_iUnion₂]
    exact exists₂_congr fun a _ => (mem_mul_conj_iff hγ a x).symm
  have hdisj' : ∀ a ∈ t.image (fun a => g⁻¹ * a * g), ∀ a' ∈ t.image (fun a => g⁻¹ * a * g),
      ((S * {a}) ∩ (S * {a'})).Nonempty → a = a' := by
    simp only [Finset.mem_image]
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩ ⟨x, hx, hx'⟩
    rw [hdisj b hb b' hb' ⟨g * x * g⁻¹, (mem_mul_conj_iff hγ b x).1 hx,
      (mem_mul_conj_iff hγ b' x).1 hx'⟩]
  have h1 := coe_doubleCosetMap_eq_sum _ α f ht hdisj
  have h2 := coe_doubleCosetMap_eq_sum _ α f ht' hdisj'
  rw [Finset.sum_image hinj] at h2
  have hdet : ∀ a ∈ t, 0 < (((g⁻¹ * a * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    intro a ha
    have hmem : a ∈ {x : GL (Fin 2) ℝ | ∃ y ∈ heckeSetGamma1 N p,
        (x : Matrix (Fin 2) (Fin 2) ℝ) = y.map (Int.cast : ℤ → ℝ)} := by
      rw [← hD, ht]
      exact Set.mem_biUnion ha ⟨1, Subgroup.one_mem _, a, rfl, one_mul a⟩
    obtain ⟨y, hy, hay⟩ := hmem
    have hg1 : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [hg, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.det_coe]
    have hg2 : ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [hg, ← map_inv, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
        Matrix.SpecialLinearGroup.det_coe]
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hg1, hg2, one_mul, mul_one,
      hay]
    rw [show y.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix y from rfl,
      ← RingHom.map_det, (mem_heckeSetGamma1.1 hy).1]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_pos]
    exact hp.pos
  have hterm : ∀ a ∈ t, ⇑f ∣[k] (a * g) = ε ((γ 1 1 : ℤ) : ZMod N) • ⇑f ∣[k] (g⁻¹ * a * g) := by
    intro a ha
    rw [show a * g = g * (g⁻¹ * a * g) by group, SlashAction.slash_mul, hf γ hγ,
      ModularForm.smul_slash, UpperHalfPlane.σ, Matrix.GeneralLinearGroup.val_det_apply]
    simp only [hdet a ha, ↓reduceIte]
    rfl
  change ⇑(doubleCosetMap _ α f) ∣[k] g = ε ((γ 1 1 : ℤ) : ZMod N) • ⇑(doubleCosetMap _ α f)
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  rw [SlashAction.sum_slash, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← SlashAction.slash_mul, hterm a ha]

end ModularForm
