/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PhyslibExt.Chemistry.VariationalPerturbationHuckel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


/-!
# The honeycomb nearest-neighbour tight-binding model

The nearest-neighbour hopping operator on the planar honeycomb lattice.

## i. Overview

`WantedExt.Physics.honeycombBravais`, `WantedExt.Physics.honeycombBond`,
`WantedExt.Physics.honeycombSites` and `WantedExt.Physics.honeycombGraph` describe the triangular
Bravais lattice, its three bond vectors, the two sublattices and their symmetrised bonds.

## ii. Key results

`WantedExt.Physics.honeycomb_tightBinding` proves that, for nearest-neighbour distance `a > 0`
and real hopping energy `t`, every site has three neighbours and the complex ℓ² hopping operator
has norm at most `3 |t|`, is self-adjoint, and has Hückel matrices as its finite compressions.
The operator is constructed from the three involutions exchanging the ends of each bond type.

## iii. Table of contents

A. Lattice sites and bonds; B. The hopping operator; C. The tight-binding theorem.

## iv. References

Source: A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, *The
electronic properties of graphene*, Reviews of Modern Physics 81 (2009), 109–162,
doi:10.1103/RevModPhys.81.109, Eqs. (1)–(5) of arXiv:0709.1163v2 with `t' = 0`, and Fig. 2.
The description of graphene analogues follows D. Sheberla et al., *High electrical conductivity in
Ni₃(2,3,6,7,10,11-hexaiminotriphenylene)₂, a semiconducting metal–organic graphene analogue*,
Journal of the American Chemical Society 136 (2014), doi:10.1021/ja502765n.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Physics

open PhyslibExt.Chemistry.VariationalPerturbationHuckel
open scoped lp InnerProductSpace

/-! ## A. Lattice sites and bonds -/

/-- The triangular Bravais lattice `Λ = {m a₁ + n a₂ | m n : ℤ}` of the honeycomb lattice with
nearest-neighbour distance `a`, spanned by `a₁ = (a / 2) (3, √3)` and `a₂ = (a / 2) (3, -√3)`. -/
noncomputable def honeycombBravais (a : ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ m n : ℤ, x = (m : ℝ) • ((a / 2) • ((3 : ℝ), √3)) + (n : ℝ) • ((a / 2) • ((3 : ℝ), -√3))}

/-- The nearest-neighbour vectors `δ₁ = (a / 2) (1, √3)`, `δ₂ = (a / 2) (1, -√3)` and
`δ₃ = -a (1, 0)` of the honeycomb lattice, indexed by `0`, `1`, `2`. -/
noncomputable def honeycombBond (a : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(a / 2) • ((1 : ℝ), √3), (a / 2) • ((1 : ℝ), -√3), -a • ((1 : ℝ), 0)]

/-- The sites `A ∪ B` of the honeycomb lattice, with sublattices `A = Λ` and `B = Λ + δ₃`. -/
noncomputable def honeycombSites (a : ℝ) : Set (ℝ × ℝ) :=
  honeycombBravais a ∪ (· + honeycombBond a 2) '' honeycombBravais a

/-- The nearest-neighbour bonds of the honeycomb lattice: each `A` site `R` is joined to the
three `B` sites `R + δⱼ`, and the relation is symmetrised. -/
noncomputable def honeycombGraph (a : ℝ) : SimpleGraph (honeycombSites a) :=
  SimpleGraph.fromRel fun u v =>
    (u : ℝ × ℝ) ∈ honeycombBravais a ∧ ∃ j, (v : ℝ × ℝ) = (u : ℝ × ℝ) + honeycombBond a j

private lemma bravais_add {a : ℝ} {x y : ℝ × ℝ}
    (hx : x ∈ honeycombBravais a) (hy : y ∈ honeycombBravais a) :
    x + y ∈ honeycombBravais a := by
  obtain ⟨m, n, rfl⟩ := hx
  obtain ⟨p, q, rfl⟩ := hy
  refine ⟨m + p, n + q, ?_⟩
  ext <;> (simp [Prod.smul_mk, smul_eq_mul]; ring)

private lemma bravais_neg {a : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ honeycombBravais a) : -x ∈ honeycombBravais a := by
  obtain ⟨m, n, rfl⟩ := hx
  refine ⟨-m, -n, ?_⟩
  ext <;> (simp [Prod.smul_mk, smul_eq_mul]; ring)

private lemma bond_shift (a : ℝ) (j : Fin 3) :
    honeycombBond a j - honeycombBond a 2 ∈ honeycombBravais a := by
  fin_cases j
  · refine ⟨1, 0, ?_⟩
    ext <;> simp [honeycombBond, Prod.smul_mk, smul_eq_mul]
    ring
  · refine ⟨0, 1, ?_⟩
    ext <;> simp [honeycombBond, Prod.smul_mk, smul_eq_mul]
    ring
  · refine ⟨0, 0, ?_⟩
    simp [honeycombBond]

private lemma sublattices_disjoint {a : ℝ} (ha : 0 < a) {x : ℝ × ℝ}
    (hx : x ∈ honeycombBravais a) :
    x ∉ (· + honeycombBond a 2) '' honeycombBravais a := by
  rintro ⟨y, ⟨p, q, hy⟩, hxy⟩
  obtain ⟨m, n, hm⟩ := hx
  have hf := congrArg Prod.fst hxy
  rw [hy, hm] at hf
  simp [honeycombBond, Prod.smul_mk, smul_eq_mul] at hf
  have hc : a * ((3 : ℝ) * ((m : ℝ) + n - p - q) + 2) = 0 := by
    nlinarith [hf]
  have hh := (mul_eq_zero.mp hc).resolve_left (ne_of_gt ha)
  have hz : (3 : ℤ) * (m + n - p - q) + 2 = 0 := by exact_mod_cast hh
  omega

private lemma bond_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (honeycombBond a) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  intro i j h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;>
    simp [honeycombBond, Prod.smul_mk, smul_eq_mul] at h1 h2 ⊢ <;> nlinarith

private lemma bond_ne_zero {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    honeycombBond a j ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  fin_cases j <;> simp [honeycombBond, Prod.smul_mk, smul_eq_mul] at h1 <;> linarith

private lemma plus_bond_mem {a : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ honeycombBravais a) (j : Fin 3) :
    x + honeycombBond a j ∈ (· + honeycombBond a 2) '' honeycombBravais a := by
  refine ⟨x + (honeycombBond a j - honeycombBond a 2),
    bravais_add hx (bond_shift a j), ?_⟩
  simp only [add_assoc, sub_add_cancel]

private lemma minus_bond_mem {a : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ (· + honeycombBond a 2) '' honeycombBravais a) (j : Fin 3) :
    x - honeycombBond a j ∈ honeycombBravais a := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hh := bravais_add hy (bravais_neg (bond_shift a j))
  simpa only [neg_sub, add_sub_assoc] using hh

/-- Add the selected bond vector at a Bravais site and subtract it at any other site. -/
private noncomputable def swapBond {a : ℝ} (j : Fin 3)
    (v : honeycombSites a) : honeycombSites a := by
  classical
  exact if hv : (v : ℝ × ℝ) ∈ honeycombBravais a then
    ⟨v + honeycombBond a j, Or.inr (plus_bond_mem hv j)⟩
  else ⟨v - honeycombBond a j, Or.inl (minus_bond_mem (v.property.resolve_left hv) j)⟩

private lemma swapBond_involutive {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    Function.Involutive (swapBond j : honeycombSites a → honeycombSites a) := by
  classical
  intro v
  by_cases hv : (v : ℝ × ℝ) ∈ honeycombBravais a
  · have hn : (v : ℝ × ℝ) + honeycombBond a j ∉ honeycombBravais a := by
      intro h
      exact sublattices_disjoint ha h (plus_bond_mem hv j)
    apply Subtype.ext
    simp [swapBond, hv, hn]
  · have hm := minus_bond_mem (v.property.resolve_left hv) j
    apply Subtype.ext
    simp [swapBond, hv, hm]

private lemma swapBond_injective {a : ℝ} (ha : 0 < a) (v : honeycombSites a) :
    Function.Injective (fun j : Fin 3 => swapBond j v) := by
  classical
  intro i j hij
  have h := congrArg Subtype.val hij
  by_cases hv : (v : ℝ × ℝ) ∈ honeycombBravais a
  · apply bond_injective ha
    simpa [swapBond, hv] using h
  · apply bond_injective ha
    simpa [swapBond, hv] using h

private lemma swapBond_ne {a : ℝ} (ha : 0 < a) (j : Fin 3) (v : honeycombSites a) :
    swapBond j v ≠ v := by
  classical
  intro h
  have hh := congrArg Subtype.val h
  by_cases hv : (v : ℝ × ℝ) ∈ honeycombBravais a
  · apply bond_ne_zero ha j
    simpa [swapBond, hv] using hh
  · apply bond_ne_zero ha j
    simpa [swapBond, hv] using hh

private lemma adjacency_swap {a : ℝ} (ha : 0 < a) (v u : honeycombSites a) :
    (honeycombGraph a).Adj v u ↔ ∃ j : Fin 3, swapBond j v = u := by
  classical
  change (v ≠ u ∧ ((↑v ∈ honeycombBravais a ∧ ∃ j, ↑u = ↑v + honeycombBond a j) ∨
    (↑u ∈ honeycombBravais a ∧ ∃ j, ↑v = ↑u + honeycombBond a j))) ↔ _
  constructor
  · rintro ⟨_, ⟨hv, j, hj⟩ | ⟨hu, j, hj⟩⟩
    · exact ⟨j, Subtype.ext (by simpa [swapBond, hv] using hj.symm)⟩
    · have hv : (v : ℝ × ℝ) ∉ honeycombBravais a := by
        intro hv
        exact sublattices_disjoint ha hv (hj ▸ plus_bond_mem hu j)
      refine ⟨j, Subtype.ext ?_⟩
      simp only [swapBond, dite_eq_right hv]
      rw [hj, add_sub_cancel_right]
  · rintro ⟨j, rfl⟩
    refine ⟨(swapBond_ne ha j v).symm, ?_⟩
    by_cases hv : (v : ℝ × ℝ) ∈ honeycombBravais a
    · exact Or.inl ⟨hv, j, by simp [swapBond, hv]⟩
    · refine Or.inr ⟨?_, j, ?_⟩
      · simpa [swapBond, hv] using minus_bond_mem (v.property.resolve_left hv) j
      · simp [swapBond, hv]

private lemma neighbor_range {a : ℝ} (ha : 0 < a) (v : honeycombSites a) :
    (honeycombGraph a).neighborSet v = Set.range (fun j : Fin 3 => swapBond j v) := by
  ext u
  exact adjacency_swap ha v u

/-- For positive bond length, identify the three bond labels with the neighbours of a given site. -/
private noncomputable def neighborEquiv {a : ℝ} (ha : 0 < a) (v : honeycombSites a) :
    Fin 3 ≃ (honeycombGraph a).neighborSet v :=
  Equiv.ofBijective (fun j => ⟨swapBond j v, (adjacency_swap ha v _).2 ⟨j, rfl⟩⟩)
    ⟨fun _ _ h => swapBond_injective ha v (congrArg Subtype.val h),
      fun u => by
        obtain ⟨j, hj⟩ := (adjacency_swap ha v u).1 u.property
        exact ⟨j, Subtype.ext hj⟩⟩

/-- For positive bond length, the permutation of sites that exchanges the ends of the selected
bonds. -/
private noncomputable def swapEquiv {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    honeycombSites a ≃ honeycombSites a :=
  (swapBond_involutive ha j).toPerm

/-! ## B. The hopping operator -/

/-- The linear isometry equivalence on complex ℓ² given by precomposition with an index
permutation. -/
private noncomputable def permuteL2 {V : Type*} (e : V ≃ V) :
    ℓ²(V, ℂ) ≃ₗᵢ[ℂ] ℓ²(V, ℂ) where
  toFun ψ := ⟨fun v => ψ (e v), memℓp_gen
    (e.summable_iff.2 ((lp.memℓp ψ).summable (by norm_num)))⟩
  invFun ψ := ⟨fun v => ψ (e.symm v), memℓp_gen
    (e.symm.summable_iff.2 ((lp.memℓp ψ).summable (by norm_num)))⟩
  left_inv ψ := by ext v; exact congrArg ψ (e.apply_symm_apply v)
  right_inv ψ := by ext v; exact congrArg ψ (e.symm_apply_apply v)
  map_add' ψ φ := by ext v; rfl
  map_smul' c ψ := by ext v; rfl
  norm_map' ψ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact e.tsum_eq (fun v => ‖ψ v‖ ^ (2 : ℝ))

/-- The bounded linear operator that pulls a wave function back along the selected bond
permutation. -/
private noncomputable def bondOperator {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    ℓ²(honeycombSites a, ℂ) →L[ℂ] ℓ²(honeycombSites a, ℂ) :=
  (permuteL2 (swapEquiv ha j)).toLinearIsometry.toContinuousLinearMap

private lemma bondOperator_apply {a : ℝ} (ha : 0 < a) (j : Fin 3)
    (ψ : ℓ²(honeycombSites a, ℂ)) (v : honeycombSites a) :
    bondOperator ha j ψ v = ψ (swapBond j v) := rfl

private lemma bondOperator_selfAdjoint {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    IsSelfAdjoint (bondOperator ha j) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
  intro ψ φ
  have hi : permuteL2 (swapEquiv ha j) (permuteL2 (swapEquiv ha j) φ) = φ := by
    ext v
    exact congrArg φ (swapBond_involutive ha j v)
  calc
    ⟪bondOperator ha j ψ, φ⟫_ℂ =
        ⟪permuteL2 (swapEquiv ha j) ψ,
          permuteL2 (swapEquiv ha j) (permuteL2 (swapEquiv ha j) φ)⟫_ℂ := by rw [hi]; rfl
    _ = ⟪ψ, bondOperator ha j φ⟫_ℂ :=
      (permuteL2 (swapEquiv ha j)).inner_map_map ψ (permuteL2 (swapEquiv ha j) φ)

/-- The sum of the three bond operators multiplied by the negative of the real hopping energy. -/
private noncomputable def hoppingOperator {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ℓ²(honeycombSites a, ℂ) →L[ℂ] ℓ²(honeycombSites a, ℂ) :=
  -(t : ℂ) • ∑ j : Fin 3, bondOperator ha j

private lemma hoppingOperator_apply {a : ℝ} (ha : 0 < a) (t : ℝ)
    (ψ : ℓ²(honeycombSites a, ℂ)) (v : honeycombSites a) :
    hoppingOperator ha t ψ v = -(t : ℂ) * ∑' u : (honeycombGraph a).neighborSet v, ψ u := by
  classical
  have hsum := (neighborEquiv ha v).tsum_eq (fun u => ψ u)
  rw [tsum_fintype] at hsum
  rw [← hsum]
  simp only [hoppingOperator, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    sum_apply, lp.coeFn_sum, Finset.sum_apply, smul_eq_mul, bondOperator_apply]
  rfl

private lemma hoppingOperator_norm {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖hoppingOperator ha t‖ ≤ 3 * |t| := by
  have hb (j : Fin 3) : ‖bondOperator ha j‖ ≤ 1 :=
    (permuteL2 (swapEquiv ha j)).toLinearIsometry.norm_toContinuousLinearMap_le
  calc
    ‖hoppingOperator ha t‖ ≤ ‖-(t : ℂ)‖ * ‖∑ j : Fin 3, bondOperator ha j‖ :=
      norm_smul_le (-(t : ℂ)) (∑ j : Fin 3, bondOperator ha j)
    _ ≤ ‖-(t : ℂ)‖ * ∑ j : Fin 3, ‖bondOperator ha j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖-(t : ℂ)‖ * ∑ _j : Fin 3, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hb j)) (norm_nonneg _)
    _ = 3 * |t| := by simp [Complex.norm_real, Real.norm_eq_abs, mul_comm]

private lemma hoppingOperator_selfAdjoint {a : ℝ} (ha : 0 < a) (t : ℝ) :
    IsSelfAdjoint (hoppingOperator ha t) := by
  have hs : IsSelfAdjoint (∑ j : Fin 3, bondOperator ha j) :=
    isSelfAdjoint_sum Finset.univ (x := fun j : Fin 3 => bondOperator ha j)
      (fun j _ => bondOperator_selfAdjoint ha j)
  have hc : IsSelfAdjoint (-(t : ℂ)) := by simp [IsSelfAdjoint]
  exact hc.smul hs

open scoped Classical in
private lemma hoppingOperator_entry {a : ℝ} (ha : 0 < a) (t : ℝ)
    (v u : honeycombSites a) :
    ⟪lp.single 2 v (1 : ℂ), hoppingOperator ha t (lp.single 2 u 1)⟫_ℂ =
      if (honeycombGraph a).Adj v u then -(t : ℂ) else 0 := by
  classical
  have hsum : (∑' w : (honeycombGraph a).neighborSet v,
      lp.single (E := fun _ : honeycombSites a => ℂ) 2 u (1 : ℂ) w) =
      if (honeycombGraph a).Adj v u then (1 : ℂ) else 0 := by
    by_cases h : (honeycombGraph a).Adj v u
    · rw [ite_eq_left h, tsum_eq_single (⟨u, h⟩ : (honeycombGraph a).neighborSet v)]
      · exact lp.single_apply_self 2 u 1
      · intro w hw
        apply lp.single_apply_ne
        intro hwu
        exact hw (Subtype.ext hwu)
    · rw [ite_eq_right h]
      have hz (w : (honeycombGraph a).neighborSet v) :
          lp.single (E := fun _ : honeycombSites a => ℂ) 2 u (1 : ℂ) w = 0 := by
        apply lp.single_apply_ne
        intro hwu
        exact h (hwu ▸ w.property)
      simp only [hz, tsum_zero]
  simp only [lp.inner_single_left, RCLike.inner_apply,
    hoppingOperator_apply, hsum]
  split_ifs <;> simp

/-! ## C. The tight-binding theorem -/

/-- **The honeycomb nearest-neighbour tight-binding model.** Let `a > 0`, let `Λ` be the
triangular lattice spanned by `a₁ = (a / 2) (3, √3)` and `a₂ = (a / 2) (3, -√3)`
(`honeycombBravais`), let `δ₁ = (a / 2) (1, √3)`, `δ₂ = (a / 2) (1, -√3)`, `δ₃ = -a (1, 0)`
(`honeycombBond`), and let the honeycomb lattice have sites `A ∪ B` with `A = Λ` and
`B = Λ + δ₃` (`honeycombSites`), each `A` site `R` being joined to the three `B` sites `R + δⱼ`
(`honeycombGraph`). Then every site has exactly three nearest neighbours, and for every real
hopping energy `t` there is a bounded operator `H` on `ℓ²(A ∪ B; ℂ)` with
`(H ψ)(v) = -t ∑_{u ∼ v} ψ(u)`, the sum running over the three nearest neighbours `u` of `v`,
such that `‖H‖ ≤ 3 |t|`, `H` is self-adjoint, and for every finite family of distinct sites
`e : Fin n ↪ A ∪ B` the matrix `⟪δ_{e i}, H δ_{e j}⟫` of the compression of `H` to their span is
the Hückel matrix `huckelMatrix 0 (-t) G` of the induced graph `G` on those sites, that is
`α = 0` and `β = -t`. The formula determines `H`, which is the nearest-neighbour model for one
spin.

Source: A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, *The
electronic properties of graphene*, Reviews of Modern Physics 81 (2009), 109–162,
doi:10.1103/RevModPhys.81.109, Eqs. (1)–(5) of arXiv:0709.1163v2 with `t' = 0`, and Fig. 2.
The description of graphene analogues follows D. Sheberla et al., *High electrical conductivity in
Ni₃(2,3,6,7,10,11-hexaiminotriphenylene)₂, a semiconducting metal–organic graphene analogue*,
Journal of the American Chemical Society 136 (2014), doi:10.1021/ja502765n. -/
public theorem honeycomb_tightBinding {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∀ v : honeycombSites a, ((honeycombGraph a).neighborSet v).ncard = 3) ∧
    ∃ H : ℓ²(honeycombSites a, ℂ) →L[ℂ] ℓ²(honeycombSites a, ℂ),
      (∀ (ψ : ℓ²(honeycombSites a, ℂ)) (v : honeycombSites a),
        H ψ v = -(t : ℂ) * ∑' u : (honeycombGraph a).neighborSet v, ψ u) ∧
      ‖H‖ ≤ 3 * |t| ∧ IsSelfAdjoint H ∧
      ∀ (n : ℕ) (e : Fin n ↪ honeycombSites a) (i j : Fin n),
        haveI := Classical.decRel ((honeycombGraph a).comap e).Adj
        ⟪lp.single 2 (e i) (1 : ℂ), H (lp.single 2 (e j) 1)⟫_ℂ =
          (huckelMatrix 0 (-t) ((honeycombGraph a).comap e) i j : ℂ)
    := by
  classical
  refine ⟨?_, hoppingOperator ha t, hoppingOperator_apply ha t,
    hoppingOperator_norm ha t, hoppingOperator_selfAdjoint ha t, ?_⟩
  · intro v
    rw [neighbor_range ha v, Set.ncard_range_of_injective (swapBond_injective ha v)]
    simp
  · intro n e i j
    rw [hoppingOperator_entry ha t]
    simp only [huckelMatrix, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul,
      SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj]
    split_ifs <;> simp

end WantedExt.Physics
