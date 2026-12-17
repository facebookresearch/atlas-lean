/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetOperator
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The double coset operator `[Γ α Γ]_2` on weight-two cusp forms of level `N`

For a group `Γ` of level `N` (a subgroup of `SL(2, ℤ)` with `Γ₁(N) ≤ Γ ≤ Γ₀(N)`) and
`α ∈ GL₂(ℚ)` with `det α > 0`, `CongruenceSubgroup.doubleCosetOperatorWeightTwo` is the
`ℂ`-linear double coset operator on `S₂(Γ)`, bundled with the formula
`f ∣ [Γ α Γ]_2 = ∑_ν f ∣[2] α_ν` for every finite disjoint decomposition
`Γ α Γ = ⨆_ν Γ α_ν` into right cosets inside `GL₂(ℚ)`.

Its value is `CuspForm.doubleCosetOperator` for the image of `Γ` in `GL₂(ℝ)`, which is arithmetic
because `Γ` contains `Γ₁(N)` and so has finite index in `SL(2, ℤ)`; a decomposition inside
`GL₂(ℚ)` maps to one inside `GL₂(ℝ)` under the injective map `GL₂(ℚ) → GL₂(ℝ)`, so the formula
follows from `CuspForm.coe_doubleCosetMap_eq_sum`.
-/

public section

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace CongruenceSubgroup

/- The map `GL₂(ℚ) → GL₂(ℝ)` induced by the inclusion `ℚ → ℝ` is injective. -/
private theorem map_castHom_injective :
    Function.Injective
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (Rat.castHom ℝ)) := by
  intro a b h
  ext i j
  have := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) i j) h
  simpa using this

/- The image of `Γ` in `GL₂(ℝ)` is the image under `GL₂(ℚ) → GL₂(ℝ)` of its image in
`GL₂(ℚ)`. -/
private theorem coe_eq_map_map (Γ : Subgroup SL(2, ℤ)) :
    (Γ : Subgroup (GL (Fin 2) ℝ)) =
      (Γ.map (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ)).map
        (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) := by
  rw [Subgroup.map_map]
  refine (Subgroup.map_eq_map_iff.mpr rfl).trans ?_
  congr 1
  ext g i j
  simp [Matrix.SpecialLinearGroup.mapGL]

/- A subgroup of `SL(2, ℤ)` containing `Γ₁(N)`, for `N > 0`, has arithmetic image in
`GL₂(ℝ)`. -/
private theorem isArithmetic_of_gamma1_le (Γ : Subgroup SL(2, ℤ)) (N : ℕ) (hN : 0 < N)
    (hΓ1 : Gamma1 N ≤ Γ) : (Γ : Subgroup (GL (Fin 2) ℝ)).IsArithmetic := by
  have : NeZero N := ⟨hN.ne'⟩
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ1
  exact Subgroup.isArithmetic_iff_finiteIndex.mpr inferInstance

/-- **The double coset operator $[\Gamma \alpha \Gamma]_2$ on weight-two cusp forms.**
Let $N$ be a positive integer, $\Gamma$ a group of level $N$ (a subgroup of
$\mathrm{SL}_2(\mathbb{Z})$ with $\Gamma_1(N) \le \Gamma \le \Gamma_0(N)$), and
$\alpha \in \mathrm{GL}_2(\mathbb{Q})$ with $\det \alpha > 0$. The double coset operator is the
$\mathbb{C}$-linear map
$$S_2(\Gamma) \to S_2(\Gamma), \qquad
f \mapsto f \mid [\Gamma \alpha \Gamma]_2 = \sum_\nu f \mid_2 \alpha_\nu$$
for any finite disjoint decomposition $\Gamma \alpha \Gamma = \bigsqcup_\nu \Gamma \alpha_\nu$
into right cosets. Here $S_2(\Gamma)$ is `CuspForm` of weight $2$ for the image of $\Gamma$ in
$\mathrm{GL}_2(\mathbb{R})$, the double coset is viewed in $\mathrm{GL}_2(\mathbb{Q})$ via
`Matrix.SpecialLinearGroup.mapGL`, and $\mid_2$ is Mathlib's weight-$2$ slash action applied to
the image in $\mathrm{GL}_2(\mathbb{R})$; for $\det > 0$ it is
$(f \mid_2 \beta)(z) = \det(\beta)\,(c z + d)^{-2} f(\beta z)$, Shimura's $[\beta]_2$.
The subtype quantifies over all finite disjoint decompositions, so the sum is independent of
the representatives.

Source: G. Shimura, *On the factors of the jacobian variety of a modular function field*,
J. Math. Soc. Japan 25 (1973), 523–544, §1, p. 525 and §2, p. 527;
J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Chapter I, §5, p. 83;
*Modular Forms* (UB/UAB, spring 2024), §4, Proposition 4.2. -/
@[nolint unusedArguments]
noncomputable def doubleCosetOperatorWeightTwo
    (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (α : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hN : 0 < N) (hΓ1 : Gamma1 N ≤ Γ) (hΓ0 : Γ ≤ Gamma0 N)
    (hα : 0 < (Matrix.GeneralLinearGroup.det α : ℚ)) :
    { T : CuspForm ↑Γ 2 →ₗ[ℂ] CuspForm ↑Γ 2 //
      ∀ (f : CuspForm ↑Γ 2) (t : Finset (Matrix.GeneralLinearGroup (Fin 2) ℚ)),
        let H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) :=
          Γ.map (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ)
        ((H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) * {α} *
          (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) =
          ⋃ a ∈ t, (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) * {a}) →
        (∀ a ∈ t, ∀ a' ∈ t,
          Set.Nonempty (((H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) * {a}) ∩
            ((H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) * {a'})) → a = a') →
        ⇑(T f) = ∑ a ∈ t, ⇑f ∣[(2 : ℤ)] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) a) } :=
  have := isArithmetic_of_gamma1_le Γ N hN hΓ1
  ⟨CuspForm.doubleCosetOperator (k := 2) (Γ : Subgroup (GL (Fin 2) ℝ)) α
      (by simpa using hα), by
    intro f t H ht hdisj
    classical
    set φ := Matrix.GeneralLinearGroup.map (n := Fin 2) (Rat.castHom ℝ) with hφ
    have hH : ((Γ : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) =
        φ '' (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) := by
      rw [coe_eq_map_map Γ, Subgroup.coe_map]
    have ht' : ((Γ : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) * {φ α} *
        ((Γ : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) =
        ⋃ b ∈ t.image φ, ((Γ : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) * {b} := by
      rw [Finset.set_biUnion_finset_image, hH, ← Set.image_singleton, ← Set.image_mul,
        ← Set.image_mul, ht, Set.image_iUnion₂]
      simp only [Set.image_mul, Set.image_singleton]
    have hdisj' : ∀ b ∈ t.image φ, ∀ b' ∈ t.image φ,
        ((((Γ : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) * {b}) ∩
          (((Γ : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) * {b'})).Nonempty → b = b' := by
      simp only [Finset.mem_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hne
      rw [hH, ← Set.image_singleton, ← Set.image_mul, ← Set.image_singleton, ← Set.image_mul,
        ← Set.image_inter map_castHom_injective] at hne
      rw [hdisj a ha a' ha' (Set.image_nonempty.mp hne)]
    rw [CuspForm.coe_doubleCosetOperator, CuspForm.coe_doubleCosetMap_eq_sum _ α f ht' hdisj',
      Finset.sum_image fun x _ y _ hxy => map_castHom_injective hxy]⟩

end CongruenceSubgroup

end
