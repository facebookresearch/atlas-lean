/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CharpolyFibers
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.SemisimpleClassification

/-!
# Semisimple subgroups of `GL₂(𝔽_ℓ)` with few characteristic polynomials

A subgroup `G` of `GL₂(𝔽_ℓ)` satisfies the condition `C(η, M)`
(`Matrix.GeneralLinearGroup.SatisfiesFewCharpolys`) if some subset `H` of `G` with
`|H| ≥ (1 - η) |G|` has at most `M` polynomials `det(1 - h T)`.
`Matrix.GeneralLinearGroup.exists_card_le_of_satisfiesFewCharpolys` proves Deligne and Serre's
Proposition 7.2: for `η < 1/2` the orders of the semisimple subgroups of `GL₂(𝔽_ℓ)` satisfying
`C(η, M)`, over all primes `ℓ`, are bounded.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §7.1 and Proposition 7.2, pp. 523–524.
-/

@[expose] public section

set_option autoImplicit false

namespace Matrix.GeneralLinearGroup

variable {ℓ : ℕ}

open scoped Classical in
/-- **The condition `C(η, M)` of Deligne and Serre.** A subgroup `G` of `GL₂(𝔽_ℓ)` satisfies
`C(η, M)` if there is a subset `H` of `G` with `|H| ≥ (1 - η) |G|` such that the polynomials
`det(1 - h T)`, `h ∈ H` (`Matrix.charpolyRev`), take at most `M` values. -/
def SatisfiesFewCharpolys (η M : ℝ) (G : Subgroup (GL (Fin 2) (ZMod ℓ))) : Prop :=
  ∃ H : Finset (GL (Fin 2) (ZMod ℓ)), (∀ h ∈ H, h ∈ G) ∧ (1 - η) * Nat.card G ≤ H.card ∧
    ((H.image fun h : GL (Fin 2) (ZMod ℓ) =>
      (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev).card : ℝ) ≤ M

/- If the fibers of `det(1 - h T)` on `H` have at most `B` elements, `|H| ≤ B · #{det(1 - h T)}`. -/
private theorem card_le_mul_of_fiber [Fact ℓ.Prime] (H : Finset (GL (Fin 2) (ZMod ℓ))) (B : ℕ)
    (hB : ∀ h ∈ H, (H.filter fun h' : GL (Fin 2) (ZMod ℓ) =>
      (h' : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
        (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev).card ≤ B) :
    H.card ≤ B * (H.image fun h : GL (Fin 2) (ZMod ℓ) =>
      (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev).card := by
  refine Finset.card_le_mul_card_image H B fun b hb => ?_
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hb
  exact hB h hh

/- The fibers of `det(1 - h T)` on any `H` have at most `ℓ² + ℓ` elements. -/
private theorem card_fiber_le_general [Fact ℓ.Prime] (H : Finset (GL (Fin 2) (ZMod ℓ)))
    (h : GL (Fin 2) (ZMod ℓ)) :
    (H.filter fun h' : GL (Fin 2) (ZMod ℓ) => (h' : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
      (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev).card ≤ ℓ ^ 2 + ℓ := by
  classical
  calc _ ≤ (Finset.univ.filter fun M : Matrix (Fin 2) (Fin 2) (ZMod ℓ) =>
        M.trace = (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace ∧
          M.det = (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det).card := by
        refine Finset.card_le_card_of_injOn (fun g => (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)))
          (fun g hg => ?_) (fun g _ g' _ hgg => Units.ext hgg)
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hg
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact trace_eq_and_det_eq_of_charpolyRev_eq hg.2
    _ ≤ Fintype.card (ZMod ℓ) ^ 2 + Fintype.card (ZMod ℓ) := card_filter_trace_det_le _ _
    _ = ℓ ^ 2 + ℓ := by rw [ZMod.card]

/- The fibers of `det(1 - h T)` on a subset `H` of a Cartan subgroup have at most `2` elements. -/
private theorem card_fiber_le_cartan [Fact ℓ.Prime] {T : Subgroup (GL (Fin 2) (ZMod ℓ))}
    (hT : IsCartanSubgroup T) (H : Finset (GL (Fin 2) (ZMod ℓ))) (hH : ∀ h ∈ H, h ∈ T)
    (h : GL (Fin 2) (ZMod ℓ)) :
    (H.filter fun h' : GL (Fin 2) (ZMod ℓ) => (h' : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
      (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev).card ≤ 2 := by
  classical
  obtain ⟨A, hA, rfl⟩ := hT
  rw [← Finset.card_image_of_injective _ (fun (g g' : GL (Fin 2) (ZMod ℓ))
    (hgg : (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = g') => Units.ext hgg)]
  refine card_le_two_of_isCartanSubalgebra hA (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).trace
    (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det _ fun y hy => ?_
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_filter] at hg
  exact ⟨((Submonoid.mem_units_iff _ _).1 (hH g hg.1)).1,
    trace_eq_and_det_eq_of_charpolyRev_eq hg.2⟩

/- The fibers of `det(1 - h T)` on a subset `H` of `G` have at most `2 |π(G)|` elements. -/
private theorem card_fiber_le_image [Fact ℓ.Prime] (G : Subgroup (GL (Fin 2) (ZMod ℓ)))
    (H : Finset (GL (Fin 2) (ZMod ℓ))) (hH : ∀ h ∈ H, h ∈ G) (h : GL (Fin 2) (ZMod ℓ)) :
    (H.filter fun h' : GL (Fin 2) (ZMod ℓ) => (h' : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev =
      (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev).card ≤
      2 * Nat.card (G.map (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ))))) := by
  classical
  refine le_trans (Finset.card_le_card fun g hg => ?_)
    (card_filter_det_eq_le G (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).det)
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨Finset.mem_univ _, hH g hg.1, (trace_eq_and_det_eq_of_charpolyRev_eq hg.2).2⟩

/-- **Semisimple subgroups of `GL₂(𝔽_ℓ)` with few characteristic polynomials have bounded order.**
Let `η < 1/2` and `M` be real numbers. There is a constant `A = A(η, M)` such that for every prime
`ℓ` and every semisimple subgroup `G` of `GL₂(𝔽_ℓ)` (every `G`-stable line of `𝔽_ℓ²` has a
`G`-stable complement) satisfying the condition `C(η, M)` (`SatisfiesFewCharpolys`), `|G| ≤ A`.

By `semisimple_classification`, `G` falls in one of four cases:
* (a) `G ⊇ SL₂(𝔽_ℓ)`: at most `ℓ² + ℓ` elements of `GL₂(𝔽_ℓ)` share `det(1 - h T)`
  (`card_filter_trace_det_le`), so `(1 - η) ℓ (ℓ² - 1) ≤ (1 - η) |G| ≤ |H| ≤ (ℓ² + ℓ) M`, that is
  `ℓ ≤ 1 + M / (1 - η)`, and `|G| ≤ |GL₂(𝔽_ℓ)| ≤ ℓ⁴`;
* (b) `G ≤ T` for a Cartan subgroup `T`: at most `2` elements of `T` share `det(1 - h T)`
  (`card_le_two_of_isCartanSubalgebra`), so `|G| ≤ 2 M / (1 - η)`;
* (c) `G ≤ N(T)` and `G ⊄ T`: for `ℓ = 2`, `|G| ≤ |GL₂(𝔽₂)| = 6`; for `ℓ` odd, `|G| ≤ 2 |G ∩ T|`
  (`card_le_two_mul_card_inf_of_le_normalizer`), so `H ∩ T` has at least `(1 - 2η) |G ∩ T|` elements
  and (b) gives `|G| ≤ 4 M / (1 - 2η)`;
* (d) the image of `G` in `PGL₂(𝔽_ℓ)` is `A₄`, `S₄` or `A₅`, of order at most `60`: at most `120`
  elements of `G` share a determinant (`card_filter_det_eq_le`), so `|G| ≤ 120 M / (1 - η)`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), §7.1, p. 523, for the condition `C(η, M)`, and Proposition 7.2 and its proof, cases (a)–(d),
p. 524. -/
theorem exists_card_le_of_satisfiesFewCharpolys (η M : ℝ) (hη : η < 1 / 2) :
    ∃ A : ℝ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (G : Subgroup (GL (Fin 2) (ZMod ℓ))),
      (∀ L : Submodule (ZMod ℓ) (Fin 2 → ZMod ℓ), Module.finrank (ZMod ℓ) L = 1 →
        (∀ g ∈ G, ∀ v ∈ L, (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ v ∈ L) →
        ∃ L' : Submodule (ZMod ℓ) (Fin 2 → ZMod ℓ), IsCompl L L' ∧
          ∀ g ∈ G, ∀ v ∈ L', (g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) *ᵥ v ∈ L') →
      SatisfiesFewCharpolys η M G → (Nat.card G : ℝ) ≤ A := by
  classical
  have h1η : 0 < 1 - η := by linarith
  have h2η : 0 < 1 - 2 * η := by linarith
  refine ⟨max (max ((1 + M / (1 - η)) ^ 4) (2 * M / (1 - η)))
    (max (max (4 * M / (1 - 2 * η)) 6) (120 * M / (1 - η))), fun ℓ _ G hss hC => ?_⟩
  have hp := (Fact.out : ℓ.Prime)
  obtain ⟨H, hHG, hHcard, hHM⟩ := hC
  set cp : GL (Fin 2) (ZMod ℓ) → Polynomial (ZMod ℓ) := fun h =>
    (h : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpolyRev
  set m := (H.image cp).card
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- from a fiber bound `B` on `H` to `|G| ≤ B M / (1 - η)`
  have hgen : ∀ B : ℕ, H.card ≤ B * m → (Nat.card G : ℝ) ≤ B * M / (1 - η) := fun B hB => by
    rw [le_div_iff₀ h1η]
    have : (H.card : ℝ) ≤ B * m := by exact_mod_cast hB
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  rcases semisimple_classification hss with hSL | ⟨T, hT, hGT⟩ | ⟨T, hT, hGN, hGT⟩ | hA4 | hS4 | hA5
  · -- (a)
    refine le_max_of_le_left (le_max_of_le_left ?_)
    have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hp.two_le
    have hH : (H.card : ℝ) ≤ (ℓ ^ 2 + ℓ) * m := by
      have := card_le_mul_of_fiber H (ℓ ^ 2 + ℓ) fun h _ => card_fiber_le_general H h
      exact_mod_cast this
    -- `|SL₂(𝔽_ℓ)| = ℓ (ℓ² - 1)` and `|GL₂(𝔽_ℓ)| ≤ ℓ⁴`
    have hGL : (Nat.card (GL (Fin 2) (ZMod ℓ)) : ℝ) = (ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) := by
      rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
        Nat.cast_sub (Nat.le_self_pow two_ne_zero ℓ)]
      push_cast; ring
    have hunits : (Nat.card (ZMod ℓ)ˣ : ℝ) = ℓ - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp,
        Nat.cast_sub hp.one_le]
      simp
    have hSLcard : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ)) : ℝ) =
        ℓ * (ℓ ^ 2 - 1) := by
      have h := Matrix.card_SL_mul_card_units (n := Fin 2) (R := ZMod ℓ)
      have h' : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ)) : ℝ) * (ℓ - 1) =
          (ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) := by
        rw [← hunits, ← hGL]; exact_mod_cast h
      have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
      field_simp at h' ⊢
      nlinarith [h']
    have hGge : (ℓ : ℝ) * (ℓ ^ 2 - 1) ≤ Nat.card G := by
      rw [← hSLcard]
      exact_mod_cast Nat.card_le_card_of_injective
        (fun X => (⟨Matrix.SpecialLinearGroup.toGL X, hSL X⟩ : G))
        fun X Y hXY => Matrix.SpecialLinearGroup.toGL_injective (congrArg Subtype.val hXY)
    have hGle : (Nat.card G : ℝ) ≤ ℓ ^ 4 := by
      have : Nat.card G ≤ Nat.card (GL (Fin 2) (ZMod ℓ)) := Subgroup.card_le_card_group G
      have h2 : (Nat.card G : ℝ) ≤ (ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) := by
        rw [← hGL]; exact_mod_cast this
      have h3 : 0 ≤ (ℓ : ℝ) * (ℓ ^ 2 + ℓ - 1) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    -- `ℓ ≤ 1 + M / (1 - η)`
    have hℓpos : (0 : ℝ) < ℓ := by linarith
    have hHM' : (H.card : ℝ) ≤ (ℓ ^ 2 + ℓ) * M :=
      hH.trans (mul_le_mul_of_nonneg_left hHM (by positivity))
    have h3 : (1 - η) * (ℓ * (ℓ ^ 2 - 1)) ≤ (ℓ ^ 2 + ℓ) * M :=
      ((mul_le_mul_of_nonneg_left hGge h1η.le).trans hHcard).trans hHM'
    have h4 : (1 - η) * (ℓ - 1) * (ℓ ^ 2 + ℓ) ≤ M * (ℓ ^ 2 + ℓ) := by
      calc (1 - η) * (ℓ - 1) * (ℓ ^ 2 + ℓ) = (1 - η) * (ℓ * (ℓ ^ 2 - 1)) := by ring
        _ ≤ (ℓ ^ 2 + ℓ) * M := h3
        _ = M * (ℓ ^ 2 + ℓ) := by ring
    have h6 : (1 - η) * (ℓ - 1) ≤ M := le_of_mul_le_mul_right h4 (by positivity)
    have hℓ : (ℓ : ℝ) ≤ 1 + M / (1 - η) := by
      have : (ℓ : ℝ) - 1 ≤ M / (1 - η) := by
        rw [le_div_iff₀ h1η]; linarith
      linarith
    calc (Nat.card G : ℝ) ≤ ℓ ^ 4 := hGle
      _ ≤ (1 + M / (1 - η)) ^ 4 := pow_le_pow_left₀ (by linarith) hℓ 4
  · -- (b)
    refine le_max_of_le_left (le_max_of_le_right ?_)
    have := hgen 2 (card_le_mul_of_fiber H 2 fun h _ =>
      card_fiber_le_cartan hT H (fun g hg => hGT (hHG g hg)) h)
    simpa using this
  · -- (c)
    refine le_max_of_le_right (le_max_of_le_left ?_)
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      refine le_max_of_le_right ?_
      have : Nat.card G ≤ Nat.card (GL (Fin 2) (ZMod 2)) := Subgroup.card_le_card_group G
      have h6 : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
        rw [Matrix.card_GL_field]; simp [Fin.prod_univ_two]
      exact_mod_cast h6 ▸ this
    refine le_max_of_le_left ?_
    have hcardF : 2 < Fintype.card (ZMod ℓ) := by
      rw [ZMod.card]; exact lt_of_le_of_ne hp.two_le (Ne.symm hℓ2)
    have hidx := card_le_two_mul_card_inf_of_le_normalizer hcardF hT hGN
    set S := Finset.univ.filter fun g : GL (Fin 2) (ZMod ℓ) => g ∈ G
    have hScard : S.card = Nat.card G := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hSTcard : (S.filter fun g => g ∈ T).card = Nat.card (G ⊓ T : Subgroup _) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
      simp [Subgroup.mem_inf]
    have hsplitS := Finset.card_filter_add_card_filter_not (s := S) (fun g => g ∈ T)
    have hsplitH := Finset.card_filter_add_card_filter_not (s := H) (fun g => g ∈ T)
    have hHout : (H.filter fun g => g ∉ T).card ≤ (S.filter fun g => g ∉ T).card :=
      Finset.card_le_card fun g hg => by
        rw [Finset.mem_filter] at hg ⊢
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hHG g hg.1⟩, hg.2⟩
    have hH' : (H.filter fun g => g ∈ T).card ≤ 2 * m := by
      calc _ ≤ 2 * ((H.filter fun g => g ∈ T).image cp).card :=
            card_le_mul_of_fiber _ 2 fun h _ => card_fiber_le_cartan hT _
              (fun g hg => (Finset.mem_filter.1 hg).2) h
        _ ≤ 2 * m := Nat.mul_le_mul_left _ (Finset.card_le_card
            (Finset.image_subset_image (Finset.filter_subset _ _)))
    have r1 : (H.card : ℝ) = (H.filter fun g => g ∈ T).card + (H.filter fun g => g ∉ T).card := by
      exact_mod_cast hsplitH.symm
    have r2 : (Nat.card G : ℝ) =
        Nat.card (G ⊓ T : Subgroup _) + (S.filter fun g => g ∉ T).card := by
      rw [← hScard, ← hSTcard]; exact_mod_cast hsplitS.symm
    have r3 : ((H.filter fun g => g ∉ T).card : ℝ) ≤ (S.filter fun g => g ∉ T).card := by
      exact_mod_cast hHout
    have r4 : ((H.filter fun g => g ∈ T).card : ℝ) ≤ 2 * m := by exact_mod_cast hH'
    have r5 : (Nat.card G : ℝ) ≤ 2 * Nat.card (G ⊓ T : Subgroup _) := by exact_mod_cast hidx
    -- `(1 - 2η) |G ∩ T| ≤ 2 M`
    have key : (1 - 2 * η) * Nat.card (G ⊓ T : Subgroup _) ≤ 2 * M := by
      have hη0 : 0 ≤ η ∨ η < 0 := le_or_gt 0 η
      rcases hη0 with hη0 | hη0
      · nlinarith
      · exfalso
        have hHle : (H.card : ℝ) ≤ Nat.card G := by
          rw [← hScard]
          exact_mod_cast Finset.card_le_card fun g hg =>
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hHG g hg⟩
        have hg1 : (1 : ℝ) ≤ Nat.card G := by exact_mod_cast Nat.card_pos (α := G)
        nlinarith
    rw [le_div_iff₀ h2η]
    nlinarith
  all_goals
    refine le_max_of_le_right (le_max_of_le_right ?_)
    have himg :
        Nat.card (G.map (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ))))) ≤ 60 := by
      first
        | (obtain ⟨e⟩ := hA4; rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
           simp [Nat.factorial])
        | (obtain ⟨e⟩ := hS4; rw [Nat.card_congr e.toEquiv, Nat.card_perm]; simp [Nat.factorial])
        | (obtain ⟨e⟩ := hA5; rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
           simp [Nat.factorial])
    have := hgen 120 (le_trans (card_le_mul_of_fiber H _ fun h _ => card_fiber_le_image G H hHG h)
      (Nat.mul_le_mul_right _ (by omega)))
    simpa using this

end Matrix.GeneralLinearGroup

end
