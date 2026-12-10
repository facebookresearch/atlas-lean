/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Group

/-!
# Two finiteness facts about finitely generated groups

This file proves two classical finiteness statements used in the study of groups of polynomial
growth.

* The terms of the lower central series of a finitely generated nilpotent group are finitely
  generated. If `H = ⟨X⟩` with `X` finite and `Γ i` is the `i`-th term of the lower central
  series of `H`, then `Γ i` is generated modulo `Γ (i + 1)` by the iterated commutators
  `⁅⋯⁅x₀, x₁⁆, ⋯, xᵢ⁆` with `xⱼ ∈ X`, because the commutator map is multiplicative in each
  variable modulo the next term of the series. Since `Γ c = ⊥` for some `c`, a downward
  induction shows that every `Γ i` is finitely generated. See D. Robinson,
  *A Course in the Theory of Groups*, 5.2.17–5.2.18, and P. Hall, *Nilpotent groups*, notes of
  lectures given at the Canadian Mathematical Congress, Edmonton (1957).
* A finitely generated group has only finitely many subgroups of any given finite index
  (M. Hall, *The Theory of Groups* (1959); Robinson, 1.6). A subgroup of index `n` is the
  stabilizer of a point for the action on its coset space, which is a homomorphism to the
  symmetric group on `n` letters, and there are only finitely many such homomorphisms because
  each is determined by its values on a finite generating set.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.lowerCentralSeries_fg`
* `MathlibExt.GroupTheory.PolynomialGrowth.finite_setOf_index_eq`
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth

open Subgroup
open scoped commutatorElement

section LowerCentralSeries

variable {G : Type*} [Group G] {H : Subgroup G}

/-- Conjugating an element of `H.lowerCentralSeries (i + 1)` by an element of `H` changes it by
an element of `H.lowerCentralSeries (i + 2)`. -/
private lemma conj_mem_of_mem {i : ℕ} {T : Subgroup G}
    (hT : H.lowerCentralSeries (i + 1 + 1) ≤ T) {y z : G}
    (hy : y ∈ H.lowerCentralSeries (i + 1)) (hyT : y ∈ T) (hz : z ∈ H) : z * y * z⁻¹ ∈ T := by
  have h : z * y * z⁻¹ = ⁅y, z⁆⁻¹ * y := by group
  rw [h]
  exact T.mul_mem (T.inv_mem (hT (commutator_mem_commutator hy hz))) hyT

/-- If `H = ⟨X⟩` and `S ⊆ Γ i` generates `Γ i` modulo `Γ (i + 1)`, then the commutators `⁅s, x⁆`
with `s ∈ S` and `x ∈ X` generate `Γ (i + 1)` modulo `Γ (i + 2)`, where `Γ` is the lower
central series of `H`. -/
private lemma lowerCentralSeries_succ_le {X S : Set G} (hX : closure X = H) {i : ℕ}
    (hS : S ⊆ H.lowerCentralSeries i)
    (hle : H.lowerCentralSeries i ≤ closure S ⊔ H.lowerCentralSeries (i + 1)) :
    H.lowerCentralSeries (i + 1) ≤
      closure (Set.image2 (fun s x ↦ ⁅s, x⁆) S X) ⊔ H.lowerCentralSeries (i + 1 + 1) := by
  set T := closure (Set.image2 (fun s x ↦ ⁅s, x⁆) S X) ⊔ H.lowerCentralSeries (i + 1 + 1)
  set M := H.lowerCentralSeries (i + 1)
  have hT : H.lowerCentralSeries (i + 1 + 1) ≤ T := le_sup_right
  have hΓH : H.lowerCentralSeries i ≤ H := H.lowerCentralSeries_le_self i
  have hXH : ∀ {g : G}, g ∈ closure X → g ∈ H := fun hg ↦ hX ▸ hg
  have hMΓ : M ≤ H.lowerCentralSeries i := H.lowerCentralSeries_antitone (Nat.le_succ i)
  have hU : closure (S ∪ (M : Set G)) ≤ H.lowerCentralSeries i :=
    (closure_le _).mpr (Set.union_subset hS hMΓ)
  have hcomm : ∀ {a g : G}, a ∈ H.lowerCentralSeries i → g ∈ H → ⁅a, g⁆ ∈ M :=
    fun ha hg ↦ commutator_mem_commutator ha hg
  have hconj : ∀ {y z : G}, y ∈ M → y ∈ T → z ∈ H → z * y * z⁻¹ ∈ T :=
    fun hy hyT hz ↦ conj_mem_of_mem hT hy hyT hz
  -- The case of a generator `g ∈ X`, by induction on `a`.
  have hgen : ∀ g ∈ X, ∀ a ∈ closure (S ∪ (M : Set G)), ⁅a, g⁆ ∈ T := by
    intro g hg a ha
    have hgH : g ∈ H := hXH (subset_closure hg)
    induction ha using closure_induction with
    | mem a ha =>
      rcases ha with ha | ha
      · exact (le_sup_left : closure _ ≤ T) (subset_closure (Set.mem_image2_of_mem ha hg))
      · exact hT (commutator_mem_commutator ha hgH)
    | one => simp
    | mul s t hs ht ihs iht =>
      have h : ⁅s * t, g⁆ = s * ⁅t, g⁆ * s⁻¹ * ⁅s, g⁆ := by group
      rw [h]
      exact T.mul_mem (hconj (hcomm (hU ht) hgH) iht (hΓH (hU hs))) ihs
    | inv s hs ih =>
      have h : ⁅s⁻¹, g⁆ = s⁻¹ * ⁅s, g⁆⁻¹ * s⁻¹⁻¹ := by group
      rw [h]
      exact hconj (M.inv_mem (hcomm (hU hs) hgH)) (T.inv_mem ih) (H.inv_mem (hΓH (hU hs)))
  -- The general case, by induction on `g`.
  have hall : ∀ g ∈ closure X, ∀ a ∈ H.lowerCentralSeries i, ⁅a, g⁆ ∈ T := by
    intro g hg
    induction hg using closure_induction with
    | mem g hg =>
      intro a ha
      refine hgen g hg a ?_
      rw [closure_union, closure_eq]
      exact hle ha
    | one => intro a _; simp
    | mul g h hg hh ihg ihh =>
      intro a ha
      have e : ⁅a, g * h⁆ = ⁅a, g⁆ * (g * ⁅a, h⁆ * g⁻¹) := by group
      rw [e]
      exact T.mul_mem (ihg a ha) (hconj (hcomm ha (hXH hh)) (ihh a ha) (hXH hg))
    | inv g hg ih =>
      intro a ha
      have e : ⁅a, g⁻¹⁆ = g⁻¹ * ⁅a, g⁆⁻¹ * g⁻¹⁻¹ := by group
      rw [e]
      exact hconj (M.inv_mem (hcomm ha (hXH hg))) (T.inv_mem (ih a ha)) (H.inv_mem (hXH hg))
  change ⁅H.lowerCentralSeries i, H⁆ ≤ T
  rw [commutator_le]
  intro a ha g hg
  exact hall g (by rwa [hX]) a ha

/-- The iterated commutators of elements of `X` of length `n + 1`: `gens X 0 = X` and
`gens X (n + 1) = {⁅s, x⁆ | s ∈ gens X n, x ∈ X}`. -/
private def gens (X : Set G) : ℕ → Set G
  | 0 => X
  | n + 1 => Set.image2 (fun s x ↦ ⁅s, x⁆) (gens X n) X

private lemma gens_finite {X : Set G} (hX : X.Finite) (n : ℕ) : (gens X n).Finite := by
  induction n with
  | zero => exact hX
  | succ n ih => exact ih.image2 _ hX

private lemma gens_spec {X : Set G} (hX : closure X = H) (n : ℕ) :
    gens X n ⊆ H.lowerCentralSeries n ∧
      H.lowerCentralSeries n ≤ closure (gens X n) ⊔ H.lowerCentralSeries (n + 1) := by
  induction n with
  | zero =>
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [lowerCentralSeries_zero, ← hX]
      exact subset_closure hx
    · rw [lowerCentralSeries_zero]
      conv_lhs => rw [← hX]
      exact le_sup_left
  | succ n ih =>
    refine ⟨?_, lowerCentralSeries_succ_le hX ih.1 ih.2⟩
    rintro _ ⟨s, hs, x, hx, rfl⟩
    exact commutator_mem_commutator (ih.1 hs) (hX ▸ subset_closure hx)

/-- Every term `H.lowerCentralSeries i` of the lower central series of a finitely generated
nilpotent subgroup `H` of a group `G` is finitely generated. -/
theorem lowerCentralSeries_fg {G : Type*} [Group G] {H : Subgroup G} (hH : H.FG)
    (hN : Group.IsNilpotent H) (i : ℕ) : (H.lowerCentralSeries i).FG := by
  obtain ⟨X, hX, hXfin⟩ := (Subgroup.fg_iff H).mp hH
  obtain ⟨c, hc⟩ := (isNilpotent_iff_lowerCentralSeries H).mp hN
  have key : ∀ k i, c ≤ i + k → (H.lowerCentralSeries i).FG := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have h : H.lowerCentralSeries i ≤ H.lowerCentralSeries c :=
        H.lowerCentralSeries_antitone (by omega)
      rw [hc, le_bot_iff] at h
      rw [h]
      exact Subgroup.FG.bot
    | succ k ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have heq : H.lowerCentralSeries i = closure (gens X i) ⊔ H.lowerCentralSeries (i + 1) :=
        le_antisymm (gens_spec hX i).2
          (sup_le ((closure_le _).mpr (gens_spec hX i).1)
            (H.lowerCentralSeries_antitone (Nat.le_succ i)))
      rw [heq]
      have : Finite (gens X i) := (gens_finite hXfin i).to_subtype
      exact Subgroup.FG.sup inferInstance h1
  exact key c i (by omega)

end LowerCentralSeries

section FiniteIndex

/-- A finitely generated group has only finitely many homomorphisms to a finite group. -/
private lemma finite_monoidHom {K L : Type*} [Group K] [Group.FG K] [Group L] [Finite L] :
    Finite (K →* L) := by
  obtain ⟨X, hX, hXfin⟩ := Group.fg_iff.mp ‹Group.FG K›
  have : Finite X := hXfin.to_subtype
  refine Finite.of_injective (fun ρ : K →* L ↦ fun x : X ↦ ρ x) ?_
  intro ρ σ h
  exact MonoidHom.eq_of_eqOn_dense hX fun x hx ↦ congrFun h ⟨x, hx⟩

/-- A finitely generated group `K` has only finitely many subgroups of index `n`, for every
`n ≠ 0`. -/
theorem finite_setOf_index_eq {K : Type*} [Group K] [Group.FG K] {n : ℕ} (hn : n ≠ 0) :
    {H : Subgroup K | H.index = n}.Finite := by
  have : Finite (K →* Equiv.Perm (Fin n)) := finite_monoidHom
  refine (Set.finite_range fun q : (K →* Equiv.Perm (Fin n)) × Fin n ↦
    (MulAction.stabilizer (Equiv.Perm (Fin n)) q.2).comap q.1).subset ?_
  intro H hH
  have hH : Nat.card (K ⧸ H) = n := hH
  have : Finite (K ⧸ H) := Nat.finite_of_card_ne_zero (hH ▸ hn)
  let e : K ⧸ H ≃ Fin n := Finite.equivFinOfCardEq hH
  refine ⟨((e.permCongrHom : Equiv.Perm (K ⧸ H) →* Equiv.Perm (Fin n)).comp
    (MulAction.toPermHom K (K ⧸ H)), e ((1 : K) : K ⧸ H)), ?_⟩
  ext g
  simp [MulAction.mem_stabilizer_iff, Equiv.permCongrHom, Equiv.permCongr_apply,
    QuotientGroup.eq]

end FiniteIndex

end MathlibExt.GroupTheory.PolynomialGrowth
