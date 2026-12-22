/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.VectorSpaceTermDRA
public import CSLibExt.Computability.Automata.Register.HomogeneousSynthesis

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Store-Only Register Automata over `(𝔽₂^(ℕ), +, 0)`

`VectorSpaceDeterminization` shows that complementary store-only NRAs over `(𝔽₂^(ℕ), +, 0)` have an
orbit-finite Myhill–Nerode quotient, and `HierarchicalDiagonalCollapse` shows that
`(𝔽₂^(ℕ), +, 0)` has no bounded copy-only subsupports, which blocks the syntactic store-only
synthesis used over homogeneous atoms. This module studies what store-only automata can still
see.

## Main results

* `clSupp_eq_addSpan_reachable_inter_vecF2` and `clSupp_eq_addSpan_filter_vecF2`: for
  complementary store-only `A` (`r₁` registers) and `B` (`r₂` registers), the least closed support
  `W_u` of the Nerode class of any word `u` is spanned by its elements of *bounded weight*, i.e.
  lying in the span of at most `max r₁ r₂` input atoms of `u` (a hyperplane argument).
* `exists_bounded_input_support_nerodeClass_vecF2`: consequently every Nerode class `[u]` is
  supported by a set of at most `|W_u| * max r₁ r₂` input atoms of `u`;
  `exists_uniform_bounded_input_support_nerodeClass_vecF2` makes the bound uniform in `u`.
* `dra_of_oneReg_nra_and_coNra_vecF2`: if `L` is recognized by a one-register store-only NRA and
  `Lᶜ` by any store-only NRA over `(𝔽₂^(ℕ), +, 0)`, then `L` is recognized by a deterministic
  store-only register automaton (`IsDRARecognizable vecF2Structure L`). Over two variables every
  addition atom collapses to a zero test, so the language is invariant under all permutations
  fixing `0`; the homogeneous structure `(𝔽₂^(ℕ), zero)` then synthesizes the automaton.
* `evalPartial_indep_of_sumFree_vecF2` and `mem_language_iff_of_sumFree_vecF2`: on sum-free
  words (nonzero, pairwise distinct atoms, no `a + b = c` with `a ≠ b`) store-only automata only
  see the label sequence.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Atoms of store-only runs -/

section StoreOnlyAtoms

variable {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom} {S Q : Type*} {r : ℕ}

theorem Config.mem_atoms_iff_regs [DecidableEq Atom] {c : Config Q Atom r} {a : Atom} :
    a ∈ c.atoms ↔ ∃ i, c.regs i = some a := by
  simp [Config.atoms]

/-- Store-only runs only store input atoms. -/
theorem RegisterAutomaton.run_atoms_subset [DecidableEq Atom] (A : RegisterAutomaton M S Q r)
    {c₀ c : Config Q Atom r} {w : List (S × Atom)} (h : A.Run c₀ w c) :
    c.atoms ⊆ c₀.atoms ∪ wordAtoms w := by
  induction h with
  | nil c => exact Finset.subset_union_left
  | @cons c c₁ c₂ p w hs _ ih =>
    intro a ha
    have hhead : p.2 ∈ wordAtoms (p :: w) := by simp [wordAtoms]
    have htail : wordAtoms w ⊆ wordAtoms (p :: w) := fun b hb => by
      simp only [wordAtoms, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hb ⊢
      exact Or.inr hb
    rcases Finset.mem_union.mp (ih ha) with h1 | h1
    · obtain ⟨t, -, -, -, -, -, hregs⟩ := hs
      obtain ⟨i, hi⟩ := Config.mem_atoms_iff_regs.mp h1
      rw [hregs] at hi
      cases hst : t.store with
      | none =>
        rw [hst] at hi
        exact Finset.mem_union_left _ (Config.mem_atoms_iff_regs.mpr ⟨i, hi⟩)
      | some j =>
        rw [hst] at hi
        change Function.update c.regs j (some p.2) i = some a at hi
        rw [Function.update_apply] at hi
        split_ifs at hi with hij
        · exact Finset.mem_union_right _ (Option.some.inj hi ▸ hhead)
        · exact Finset.mem_union_left _ (Config.mem_atoms_iff_regs.mpr ⟨i, hi⟩)
    · exact Finset.mem_union_right _ (htail h1)

/-- Configurations reachable by a store-only automaton along `w` hold only atoms of `w`. -/
theorem RegisterAutomaton.reachable_atoms_subset [DecidableEq Atom]
    (A : RegisterAutomaton M S Q r) {w : List (S × Atom)} {c : Config Q Atom r}
    (hc : c ∈ A.reachable w) : c.atoms ⊆ wordAtoms w := by
  obtain ⟨q₀, -, hrun⟩ := hc
  intro a ha
  rcases Finset.mem_union.mp (A.run_atoms_subset hrun ha) with h | h
  · obtain ⟨i, hi⟩ := Config.mem_atoms_iff_regs.mp h
    simp [Config.init] at hi
  · exact h

end StoreOnlyAtoms

/-! ### Linear-algebra helpers over `𝔽₂^(ℕ)` -/

namespace VecF2

theorem sum_apply_vec {ι : Type*} (s : Finset ι) (f : ι → VecF2) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

theorem coord_eq_zero_of_mem_addSpan {T : Finset VecF2} {k : ℕ} (hT : ∀ v ∈ T, v k = 0)
    {x : VecF2} (hx : x ∈ addSpan T) : x k = 0 := by
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hx
  rw [sum_apply_vec]
  exact Finset.sum_eq_zero fun v hv => hT v (Finset.mem_powerset.mp hU hv)

theorem exists_fresh_coord_vec (T : Finset VecF2) : ∃ k : ℕ, ∀ v ∈ T, v k = 0 := by
  refine ⟨(T.biUnion Finsupp.support).sup id + 1, fun v hv => ?_⟩
  by_contra hvk
  have hmem : (T.biUnion Finsupp.support).sup id + 1 ∈ T.biUnion Finsupp.support :=
    Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hvk⟩
  have hle : (T.biUnion Finsupp.support).sup id + 1 ≤ (T.biUnion Finsupp.support).sup id :=
    Finset.le_sup (f := id) hmem
  omega

theorem stdBasis_ne_zero_coord (k : ℕ) : stdBasis k k ≠ 0 := by
  rw [stdBasis, Finsupp.single_eq_same]
  exact one_ne_zero

theorem addSpan_subset_of {S W : Finset VecF2} (hW : IsSubspace2 W) (h : S ⊆ W) :
    addSpan S ⊆ W :=
  (addSpan_mono h).trans (addSpan_eq_self_iff.mpr hW).le

/-- Sum decomposition of the span of two subspaces of `𝔽₂^(ℕ)`. -/
theorem mem_addSpan_union_iff {C H : Finset VecF2} (hC : IsSubspace2 C) (hH : IsSubspace2 H)
    {x : VecF2} : x ∈ addSpan (C ∪ H) ↔ ∃ c ∈ C, ∃ h ∈ H, c + h = x := by
  constructor
  · intro hx
    let D : Finset VecF2 := (C ×ˢ H).image fun p => p.1 + p.2
    have hmemD : ∀ y, y ∈ D ↔ ∃ c ∈ C, ∃ h ∈ H, c + h = y := by
      intro y
      simp only [D, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨c, h⟩, ⟨hc, hh⟩, rfl⟩
        exact ⟨c, hc, h, hh, rfl⟩
      · rintro ⟨c, hc, h, hh, rfl⟩
        exact ⟨⟨c, h⟩, ⟨hc, hh⟩, rfl⟩
    have hD : IsSubspace2 D := by
      refine ⟨(hmemD 0).mpr ⟨0, hC.1, 0, hH.1, add_zero 0⟩, ?_⟩
      intro y₁ hy₁ y₂ hy₂
      obtain ⟨c₁, hc₁, h₁, hh₁, rfl⟩ := (hmemD y₁).mp hy₁
      obtain ⟨c₂, hc₂, h₂, hh₂, rfl⟩ := (hmemD y₂).mp hy₂
      exact (hmemD _).mpr ⟨c₁ + c₂, hC.2 _ hc₁ _ hc₂, h₁ + h₂, hH.2 _ hh₁ _ hh₂, by abel⟩
    have hsub : C ∪ H ⊆ D := Finset.union_subset
      (fun c hc => (hmemD c).mpr ⟨c, hc, 0, hH.1, add_zero c⟩)
      (fun h hh => (hmemD h).mpr ⟨0, hC.1, h, hh, zero_add h⟩)
    exact (hmemD x).mp (addSpan_subset_of hD hsub hx)
  · rintro ⟨c, hc, h, hh, rfl⟩
    exact (isSubspace2_addSpan _).2 c (subset_addSpan _ (Finset.mem_union_left _ hc))
      h (subset_addSpan _ (Finset.mem_union_right _ hh))

/-- Any two vectors outside a finite subspace `D` are related by an automorphism fixing `D`. -/
theorem exists_aut_fix_move_vec {D : Finset VecF2} (hD : IsSubspace2 D) {x y : VecF2}
    (hx : x ∉ D) (hy : y ∉ D) : ∃ σ : VecF2Aut, (∀ u ∈ D, σ • u = u) ∧ σ • x = y := by
  classical
  obtain ⟨k, hk⟩ := exists_fresh_coord_vec (insert x (insert y D))
  obtain ⟨τx, hτx_fix, hτx⟩ := exists_aut_move_to_fresh_basis hD hx
    (fun u hu => hk u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)))
    (hk x (Finset.mem_insert_self _ _))
  obtain ⟨τy, hτy_fix, hτy⟩ := exists_aut_move_to_fresh_basis hD hy
    (fun u hu => hk u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)))
    (hk y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  refine ⟨τy⁻¹ * τx, fun u hu => ?_, ?_⟩
  · rw [mul_smul, hτx_fix u hu, inv_smul_eq_iff, hτy_fix u hu]
  · rw [mul_smul, hτx, inv_smul_eq_iff, hτy]

/-- A proper subspace `H₀ ⊊ W` lies in a hyperplane `H` of `W`: `W = H ∪ (v + H)`. -/
theorem exists_hyperplane {H₀ W : Finset VecF2} (hH₀ : IsSubspace2 H₀) (hW : IsSubspace2 W)
    (hsub : H₀ ⊆ W) (hne : H₀ ≠ W) :
    ∃ H v, IsSubspace2 H ∧ H₀ ⊆ H ∧ H ⊆ W ∧ v ∈ W ∧ v ∉ H ∧ ∀ x ∈ W, x ∈ H ∨ x + v ∈ H := by
  classical
  let ℒ := W.powerset.filter fun T => IsSubspace2 T ∧ H₀ ⊆ T ∧ T ≠ W
  have hmem : H₀ ∈ ℒ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hH₀, Finset.Subset.rfl, hne⟩
  obtain ⟨H, hHmem, hHmax⟩ := Finset.exists_max_image ℒ Finset.card ⟨H₀, hmem⟩
  obtain ⟨hHpow, hHsub, hH₀H, hHne⟩ := Finset.mem_filter.mp hHmem
  have hHW : H ⊆ W := Finset.mem_powerset.mp hHpow
  have hssub : H ⊂ W := ⟨hHW, fun h => hHne (Finset.Subset.antisymm hHW h)⟩
  obtain ⟨v, hvW, hvH⟩ := Finset.exists_of_ssubset hssub
  have hH₁W : H ∪ H.image (v + ·) ⊆ W := Finset.union_subset hHW fun y hy => by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    exact hW.2 v hvW h (hHW hh)
  have hH₁sub : IsSubspace2 (H ∪ H.image (v + ·)) := by
    refine ⟨Finset.mem_union_left _ hHsub.1, ?_⟩
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx0 | hx1 <;> rcases Finset.mem_union.mp hy with hy0 | hy1
    · exact Finset.mem_union_left _ (hHsub.2 x hx0 y hy0)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy1
      rw [show x + (v + b) = v + (x + b) by abel]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hHsub.2 x hx0 b hb))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
      rw [show (v + a) + y = v + (a + y) by abel]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hHsub.2 a ha y hy0))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy1
      rw [show (v + a) + (v + b) = (v + v) + (a + b) by abel, add_self_vec, zero_add]
      exact Finset.mem_union_left _ (hHsub.2 a ha b hb)
  have hH₁eq : H ∪ H.image (v + ·) = W := by
    by_contra hne'
    have hH₁mem : H ∪ H.image (v + ·) ∈ ℒ := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hH₁W, hH₁sub, hH₀H.trans Finset.subset_union_left, hne'⟩
    have hlt : H.card < (H ∪ H.image (v + ·)).card := Finset.card_lt_card
      ⟨Finset.subset_union_left, fun h => hvH (h (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨0, hHsub.1, add_zero v⟩)))⟩
    exact Nat.not_lt.mpr (hHmax _ hH₁mem) hlt
  refine ⟨H, v, hHsub, hH₀H, hHW, hvW, hvH, fun x hxW => ?_⟩
  rw [← hH₁eq] at hxW
  rcases Finset.mem_union.mp hxW with h | h
  · exact Or.inl h
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    right
    have hvb : v + b + v = b := by rw [add_comm v b, add_cancel_right]
    rw [hvb]
    exact hb

end VecF2

/-! ### Bounded-weight spanning of least supports of Nerode classes -/

section BoundedSupport

variable {S : Type*}

/-- Core step of the hyperplane argument: over a hyperplane `H` of the least support `W` all of
whose bounded-weight elements lie in `H`, the automorphism `α₀` (fixing `H`, sending a fresh basis
vector to `v`) cannot change membership of any word in the residual of an automaton `X`. -/
private theorem key_hyperplane {Q : Type*} {r m : ℕ} (X : RegisterAutomaton vecF2Structure S Q r)
    {Lx : Language (S × VecF2)} (hLx : X.language = Lx) (u : List (S × VecF2))
    {W H : Finset VecF2} {v : VecF2} (hW : VecF2.IsSubspace2 W) (hH : VecF2.IsSubspace2 H)
    (hHW : H ⊆ W) (hvW : v ∈ W) (hvH : v ∉ H) (hdec : ∀ x ∈ W, x ∈ H ∨ x + v ∈ H)
    (hWspan : W ⊆ VecF2.addSpan (wordAtoms u)) {k : ℕ} (hk : ∀ a ∈ wordAtoms u, a k = 0)
    {α₀ : VecF2Aut} (hα₀H : ∀ h ∈ H, α₀ • h = h) (hα₀e : α₀ • VecF2.stdBasis k = v)
    (hinv : ∀ τ : VecF2Aut, (∀ x ∈ W, τ • x = x) →
      ∀ y, (u ++ actWord τ y ∈ Lx ↔ u ++ y ∈ Lx))
    (hS₀ : ∀ c' ∈ W, (∃ P ⊆ wordAtoms u, P.card ≤ m ∧ c' ∈ VecF2.addSpan P) → c' ∈ H)
    (hr : r ≤ m) {z : List (S × VecF2)} (hz : u ++ z ∈ Lx) (hαz : u ++ actWord α₀ z ∉ Lx) :
    False := by
  classical
  have hz' : z ∈ X.language.leftQuotient u := by
    rw [Language.mem_leftQuotient, hLx]; exact hz
  have hz'' : z ∈ (⋃ c ∈ X.reachable u, (X.configLang c : Set (List (S × VecF2)))) := by
    rw [← X.leftQuotient_language u]; exact hz'
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp hz''
  have hcatoms : c.atoms ⊆ wordAtoms u := X.reachable_atoms_subset hc
  let C := VecF2.addSpan c.atoms
  have hCs : VecF2.IsSubspace2 C := VecF2.isSubspace2_addSpan c.atoms
  let D := VecF2.addSpan (H ∪ C)
  have hDs : VecF2.IsSubspace2 D := VecF2.isSubspace2_addSpan _
  have hDspan : D ⊆ VecF2.addSpan (wordAtoms u) :=
    VecF2.addSpan_subset_of (VecF2.isSubspace2_addSpan _)
      (Finset.union_subset (hHW.trans hWspan) (VecF2.addSpan_mono hcatoms))
  have he_not : VecF2.stdBasis k ∉ D := fun h =>
    VecF2.stdBasis_ne_zero_coord k (VecF2.coord_eq_zero_of_mem_addSpan hk (hDspan h))
  have hv_in : v ∈ D := by
    by_contra hv_not
    obtain ⟨σ, hσfix, hσe⟩ := VecF2.exists_aut_fix_move_vec hDs he_not hv_not
    have hσc : σ • c = c := Config.ext rfl (funext fun i => by
      change Option.map (σ • ·) (c.regs i) = c.regs i
      cases h : c.regs i with
      | none => rfl
      | some a =>
        have ha : a ∈ c.atoms := Config.mem_atoms_iff_regs.mpr ⟨i, h⟩
        exact congrArg some (hσfix a (VecF2.subset_addSpan _ (Finset.mem_union_right _
          (VecF2.subset_addSpan _ ha)))))
    have hσz : u ++ actWord σ z ∈ Lx := by
      have h1 : actWord σ z ∈ X.configLang c := by
        have h2 := X.configLang_smul σ c
        rw [hσc] at h2
        rw [h2, mem_actLang_iff, actWord_inv_cancel]
        exact hzc
      have h3 : actWord σ z ∈ (⋃ c ∈ X.reachable u, (X.configLang c : Set (List (S × VecF2)))) :=
        Set.mem_iUnion₂.mpr ⟨c, hc, h1⟩
      rw [← X.leftQuotient_language u] at h3
      have h4 : actWord σ z ∈ X.language.leftQuotient u := h3
      rw [Language.mem_leftQuotient, hLx] at h4
      exact h4
    have hσinvH : ∀ h ∈ H, σ⁻¹ • h = h := fun h hh => by
      rw [inv_smul_eq_iff, hσfix h (VecF2.subset_addSpan _ (Finset.mem_union_left _ hh))]
    have hτv : (α₀ * σ⁻¹) • v = v := by
      calc (α₀ * σ⁻¹) • v = α₀ • (σ⁻¹ • v) := mul_smul _ _ _
        _ = α₀ • VecF2.stdBasis k := congrArg (α₀ • ·) (inv_smul_eq_iff.mpr hσe.symm)
        _ = v := hα₀e
    have hτW : ∀ x ∈ W, (α₀ * σ⁻¹) • x = x := by
      intro x hx
      rcases hdec x hx with hxH | hxvH
      · rw [mul_smul, hσinvH x hxH, hα₀H x hxH]
      · calc (α₀ * σ⁻¹) • x = (α₀ * σ⁻¹) • ((x + v) + v) := by rw [VecF2.add_cancel_right]
          _ = (α₀ * σ⁻¹) • (x + v) + (α₀ * σ⁻¹) • v := VecF2.aut_add _ _ _
          _ = (x + v) + v := by rw [hτv, mul_smul, hσinvH _ hxvH, hα₀H _ hxvH]
          _ = x := VecF2.add_cancel_right x v
    have h5 := (hinv (α₀ * σ⁻¹) hτW (actWord σ z)).mpr hσz
    rw [← actWord_mul, mul_assoc, inv_mul_cancel, mul_one] at h5
    exact hαz h5
  obtain ⟨h, hh, c', hc', hsum⟩ := (VecF2.mem_addSpan_union_iff hH hCs).mp hv_in
  have hc'eq : c' = h + v := by rw [← hsum, VecF2.add_cancel_left]
  have hc'W : c' ∈ W := by rw [hc'eq]; exact hW.2 h (hHW hh) v hvW
  have hc'H : c' ∉ H := fun hc'H => hvH (hsum ▸ hH.2 h hh c' hc'H)
  exact hc'H (hS₀ c' hc'W ⟨c.atoms, hcatoms, c.card_atoms_le.trans hr, hc'⟩)

/-- **Bounded-weight spanning of least supports.** For complementary store-only automata `A`
(`r₁` registers) and `B` (`r₂` registers) over `(𝔽₂^(ℕ), +, 0)` and any word `u`, the least closed
support `W_u` of the Nerode class `[u]` is spanned by elements of `W_u` that lie in the span of at
most `max r₁ r₂` input atoms of `u`. -/
theorem clSupp_eq_addSpan_reachable_inter_vecF2 {Q₁ Q₂ : Type*} {r₁ r₂ : ℕ}
    (A : RegisterAutomaton vecF2Structure S Q₁ r₁) (B : RegisterAutomaton vecF2Structure S Q₂ r₂)
    (hcompl : B.language = A.languageᶜ) (u : List (S × VecF2)) :
    ∃ S₀ : Finset VecF2,
      S₀ ⊆ VecF2.modClosureSystem_vecF2.clSupp
        (DataNerodeClass.mkClass (hL := A.language_equivariant) u) ∧
      (∀ x ∈ S₀, ∃ P ⊆ wordAtoms u, P.card ≤ max r₁ r₂ ∧ x ∈ VecF2.addSpan P) ∧
      VecF2.addSpan S₀ = VecF2.modClosureSystem_vecF2.clSupp
        (DataNerodeClass.mkClass (hL := A.language_equivariant) u) := by
  classical
  set q : DataNerodeClass A.language A.language_equivariant := DataNerodeClass.mkClass u
  set W := VecF2.modClosureSystem_vecF2.clSupp q
  have hWcl : VecF2.addSpan W = W := VecF2.modClosureSystem_vecF2.isClosed_clSupp q
  have hWs : VecF2.IsSubspace2 W := VecF2.addSpan_eq_self_iff.mp hWcl
  have hsupp_u : MulAction.Supports VecF2Aut ((wordAtoms u : Finset VecF2) : Set VecF2) q := by
    intro g hg
    change DataNerodeClass.mkClass (actWord g u) = DataNerodeClass.mkClass u
    rw [actWord_eq_self_of_fix_wordAtoms fun a ha => hg (Finset.mem_coe.mpr ha)]
  have hWspan : W ⊆ VecF2.addSpan (wordAtoms u) :=
    VecF2.modClosureSystem_vecF2.clSupp_subset_cl hsupp_u
  let S₀ := W.filter fun x => ∃ P ⊆ wordAtoms u, P.card ≤ max r₁ r₂ ∧ x ∈ VecF2.addSpan P
  refine ⟨S₀, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  by_contra hne
  have hH₀sub : VecF2.addSpan S₀ ⊆ W := VecF2.addSpan_subset_of hWs (Finset.filter_subset _ _)
  obtain ⟨H, v, hHs, hH₀H, hHW, hvW, hvH, hdec⟩ :=
    VecF2.exists_hyperplane (VecF2.isSubspace2_addSpan S₀) hWs hH₀sub hne
  obtain ⟨k, hk⟩ := VecF2.exists_fresh_coord_vec (wordAtoms u)
  have hkspan : ∀ x ∈ VecF2.addSpan (wordAtoms u), x k = 0 :=
    fun x hx => VecF2.coord_eq_zero_of_mem_addSpan hk hx
  obtain ⟨β₀, hβ₀H, hβ₀v⟩ := VecF2.exists_aut_move_to_fresh_basis hHs hvH
    (fun h hh => hkspan h (hWspan (hHW hh))) (hkspan v (hWspan hvW))
  have hα₀H : ∀ h ∈ H, β₀⁻¹ • h = h := fun h hh => by rw [inv_smul_eq_iff, hβ₀H h hh]
  have hα₀e : β₀⁻¹ • VecF2.stdBasis k = v := by rw [inv_smul_eq_iff, hβ₀v]
  have hinvL : ∀ τ : VecF2Aut, (∀ x ∈ W, τ • x = x) →
      ∀ y, (u ++ actWord τ y ∈ A.language ↔ u ++ y ∈ A.language) := by
    intro τ hτ y
    have hτinv : ∀ x ∈ W, τ⁻¹ • x = x := fun x hx => by rw [inv_smul_eq_iff, hτ x hx]
    have hq : τ⁻¹ • q = q := VecF2.modClosureSystem_vecF2.clSupp_supports q τ⁻¹
      fun {x} hx => hτinv x (Finset.mem_coe.mp hx)
    have hnr : nerodeRel A.language (actWord τ⁻¹ u) u := DataNerodeClass.mkClass_eq_iff.mp hq
    have h1 := isEquivariantLang_iff.mp A.language_equivariant τ⁻¹ (u ++ actWord τ y)
    rw [actWord_append, actWord_inv_cancel] at h1
    rw [← h1]
    exact (nerodeRel_iff.mp hnr) y
  have hinvLc : ∀ τ : VecF2Aut, (∀ x ∈ W, τ • x = x) →
      ∀ y, (u ++ actWord τ y ∈ A.languageᶜ ↔ u ++ y ∈ A.languageᶜ) :=
    fun τ hτ y => not_congr (hinvL τ hτ y)
  have hS₀H : ∀ c' ∈ W, (∃ P ⊆ wordAtoms u, P.card ≤ max r₁ r₂ ∧ c' ∈ VecF2.addSpan P) →
      c' ∈ H := fun c' hc' hP => hH₀H (VecF2.subset_addSpan _ (Finset.mem_filter.mpr ⟨hc', hP⟩))
  have hnot : ¬ (β₀⁻¹ • q = q) := by
    intro hfix
    have hfix' : β₀ • q = q := by
      have h := congrArg (β₀ • ·) hfix
      simp only [smul_inv_smul] at h
      exact h.symm
    have hW' : W = W.image (β₀ • ·) := by
      have h := VecF2.modClosureSystem_vecF2.clSupp_smul β₀ q
      rw [hfix'] at h
      exact h
    have hmem : β₀ • v ∈ W := by
      rw [hW']; exact Finset.mem_image_of_mem _ hvW
    rw [hβ₀v] at hmem
    exact VecF2.stdBasis_ne_zero_coord k (hkspan _ (hWspan hmem))
  have hnr : ¬ nerodeRel A.language (actWord β₀⁻¹ u) u :=
    fun h => hnot (DataNerodeClass.mkClass_eq_iff.mpr h)
  rw [nerodeRel_iff] at hnr
  obtain ⟨z, hz⟩ := not_forall.mp hnr
  have h1 := isEquivariantLang_iff.mp A.language_equivariant β₀ (actWord β₀⁻¹ u ++ z)
  rw [actWord_append, actWord_cancel_inv] at h1
  rw [← h1] at hz
  have hzz : actWord β₀⁻¹ (actWord β₀ z) = z := actWord_inv_cancel β₀ z
  by_cases hin : u ++ actWord β₀ z ∈ A.language
  · have hout : u ++ actWord β₀⁻¹ (actWord β₀ z) ∉ A.language := by
      rw [hzz]; exact fun h => hz ⟨fun _ => h, fun _ => hin⟩
    exact key_hyperplane A rfl u hWs hHs hHW hvW hvH hdec hWspan hk hα₀H hα₀e hinvL hS₀H
      (le_max_left r₁ r₂) hin hout
  · have hin' : u ++ actWord β₀ z ∈ A.languageᶜ := hin
    have hout : u ++ actWord β₀⁻¹ (actWord β₀ z) ∉ A.languageᶜ := by
      rw [hzz]
      intro hzc
      exact hz ⟨fun h => absurd h hin, fun h => absurd h hzc⟩
    exact key_hyperplane B hcompl u hWs hHs hHW hvW hvH hdec hWspan hk hα₀H hα₀e hinvLc hS₀H
      (le_max_right r₁ r₂) hin' hout

/-- `W_u` equals the span of its bounded-weight elements. -/
theorem clSupp_eq_addSpan_filter_vecF2 {Q₁ Q₂ : Type*} {r₁ r₂ : ℕ}
    (A : RegisterAutomaton vecF2Structure S Q₁ r₁) (B : RegisterAutomaton vecF2Structure S Q₂ r₂)
    (hcompl : B.language = A.languageᶜ) (u : List (S × VecF2)) :
    VecF2.modClosureSystem_vecF2.clSupp
        (DataNerodeClass.mkClass (hL := A.language_equivariant) u) =
      VecF2.addSpan ((VecF2.modClosureSystem_vecF2.clSupp
        (DataNerodeClass.mkClass (hL := A.language_equivariant) u)).filter
          fun x => ∃ P ⊆ wordAtoms u, P.card ≤ max r₁ r₂ ∧ x ∈ VecF2.addSpan P) := by
  obtain ⟨S₀, hS₀W, hS₀P, hspan⟩ := clSupp_eq_addSpan_reachable_inter_vecF2 A B hcompl u
  have hWs : VecF2.IsSubspace2 (VecF2.modClosureSystem_vecF2.clSupp
      (DataNerodeClass.mkClass (hL := A.language_equivariant) u)) :=
    VecF2.addSpan_eq_self_iff.mp (VecF2.modClosureSystem_vecF2.isClosed_clSupp _)
  apply Finset.Subset.antisymm
  · intro x hx
    rw [← hspan] at hx
    exact VecF2.addSpan_mono (fun y hy => Finset.mem_filter.mpr ⟨hS₀W hy, hS₀P y hy⟩) hx
  · exact VecF2.addSpan_subset_of hWs (Finset.filter_subset _ _)

/-- **Bounded input supports of Nerode classes.** Every Nerode class `[u]` is supported by a set of
at most `|W_u| * max r₁ r₂` input atoms of `u`, where `W_u` is its least closed support. -/
theorem exists_bounded_input_support_nerodeClass_vecF2 {Q₁ Q₂ : Type*} {r₁ r₂ : ℕ}
    (A : RegisterAutomaton vecF2Structure S Q₁ r₁) (B : RegisterAutomaton vecF2Structure S Q₂ r₂)
    (hcompl : B.language = A.languageᶜ) (u : List (S × VecF2)) :
    ∃ P ⊆ wordAtoms u,
      P.card ≤ (VecF2.modClosureSystem_vecF2.clSupp
        (DataNerodeClass.mkClass (hL := A.language_equivariant) u)).card * max r₁ r₂ ∧
      ∀ g : VecF2Aut, (∀ a ∈ P, g • a = a) →
        g • DataNerodeClass.mkClass (hL := A.language_equivariant) u =
          DataNerodeClass.mkClass u := by
  classical
  obtain ⟨S₀, hS₀W, hS₀P, hspan⟩ := clSupp_eq_addSpan_reachable_inter_vecF2 A B hcompl u
  choose! Pf hPf_sub hPf_card hPf_mem using hS₀P
  refine ⟨S₀.biUnion Pf, Finset.biUnion_subset.mpr fun x hx => hPf_sub x hx, ?_, ?_⟩
  · calc (S₀.biUnion Pf).card ≤ ∑ x ∈ S₀, (Pf x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S₀, max r₁ r₂ := Finset.sum_le_sum fun x hx => hPf_card x hx
      _ = S₀.card * max r₁ r₂ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hS₀W)
  · intro g hg
    apply VecF2.modClosureSystem_vecF2.clSupp_supports _ g
    intro x hx
    have hxW : x ∈ VecF2.addSpan S₀ := by rw [hspan]; exact Finset.mem_coe.mp hx
    refine VecF2.smul_eq_of_mem_addSpan (fun y hy => ?_) hxW
    exact VecF2.smul_eq_of_mem_addSpan
      (fun a ha => hg a (Finset.mem_biUnion.mpr ⟨y, hy, ha⟩)) (hPf_mem y hy)

/-- **Uniformly bounded input supports.** There is a bound `D`, independent of the word, such that
every Nerode class `[u]` is supported by at most `D * max r₁ r₂` input atoms of `u`. -/
theorem exists_uniform_bounded_input_support_nerodeClass_vecF2 {Q₁ Q₂ : Type*} [Finite Q₁]
    [Finite Q₂] {r₁ r₂ : ℕ} (A : RegisterAutomaton vecF2Structure S Q₁ r₁)
    (B : RegisterAutomaton vecF2Structure S Q₂ r₂) (hcompl : B.language = A.languageᶜ) :
    ∃ D : ℕ, ∀ u : List (S × VecF2), ∃ P ⊆ wordAtoms u, P.card ≤ D * max r₁ r₂ ∧
      ∀ g : VecF2Aut, (∀ a ∈ P, g • a = a) →
        g • DataNerodeClass.mkClass (hL := A.language_equivariant) u =
          DataNerodeClass.mkClass u := by
  classical
  obtain ⟨reps, -, -, hcover⟩ :=
    hasAtMostOrbits_nerodeClass_of_complementary_nras_vecF2 A B hcompl
  refine ⟨reps.sup fun q => (VecF2.modClosureSystem_vecF2.clSupp q).card, fun u => ?_⟩
  obtain ⟨P, hPu, hPcard, hPsupp⟩ := exists_bounded_input_support_nerodeClass_vecF2 A B hcompl u
  refine ⟨P, hPu, hPcard.trans (Nat.mul_le_mul_right _ ?_), hPsupp⟩
  obtain ⟨q₀, hq₀, hmem⟩ := hcover (DataNerodeClass.mkClass u) (Set.mem_univ _)
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hmem
  rw [← hg, VecF2.modClosureSystem_vecF2.clSupp_smul,
    Finset.card_image_of_injective _ (MulAction.injective g)]
  exact Finset.le_sup (f := fun q => (VecF2.modClosureSystem_vecF2.clSupp q).card) hq₀

end BoundedSupport

/-! ### One-register store-only automata: determinization through `(𝔽₂^(ℕ), zero)` -/

section OneRegister

/-- The signature of `(𝔽₂^(ℕ), zero)`: a single unary zero predicate. -/
inductive ZeroSig : ℕ → Type
  | zero : ZeroSig 1

/-- `𝔽₂^(ℕ)` with only its zero predicate: equality atoms plus one constant. -/
def zeroRelStructure : RelStructure ZeroSig VecF2 where
  interp
    | .zero, v => v 0 = 0

instance instFiniteZeroSig : Finite (Σ k, ZeroSig k) := by
  refine Finite.of_surjective (fun _ : Unit => (⟨1, .zero⟩ : Σ k, ZeroSig k)) ?_
  rintro ⟨k, R⟩
  cases R
  exact ⟨(), rfl⟩

instance instInfiniteVecF2 : Infinite VecF2 :=
  Infinite.of_injective _ VecF2.stdBasis_injective

theorem zeroAut_smul_eq_zero_iff (π : RelAut zeroRelStructure) (a : VecF2) :
    π • a = 0 ↔ a = 0 :=
  π.map_rel_iff .zero fun _ => a

theorem zeroAut_smul_zero (π : RelAut zeroRelStructure) : π • (0 : VecF2) = 0 :=
  (zeroAut_smul_eq_zero_iff π 0).mpr rfl

/-- Every automorphism of `(𝔽₂^(ℕ), +, 0)` fixes `0`, hence is an automorphism of
`(𝔽₂^(ℕ), zero)`. -/
def zeroAutHom : VecF2Aut →* RelAut zeroRelStructure where
  toFun g := ⟨g.toEquiv, fun {_} R v => by
    cases R
    exact g.map_rel_iff .zero v⟩
  map_one' := RelAut.ext rfl
  map_mul' _ _ := RelAut.ext rfl

/-- `(𝔽₂^(ℕ), zero)` is homogeneous. -/
theorem homogeneous_zeroRelStructure : Homogeneous zeroRelStructure := by
  classical
  intro S f hf
  have hzero : ∀ a : S, (a.1 = 0 ↔ f a = 0) := fun a => hf.2 1 .zero fun _ => a
  let S' : Finset VecF2 := insert 0 S
  let f' : S' → VecF2 := fun x => if h : x.1 ∈ S then f ⟨x.1, h⟩ else 0
  have hf'_val : ∀ (x : S') (h : x.1 ∈ S), f' x = f ⟨x.1, h⟩ := fun x h => by
    simp only [f', h, ↓reduceDIte]
  have hf'_zero : ∀ x : S', x.1 = 0 → f' x = 0 := fun x hx => by
    by_cases h : x.1 ∈ S
    · rw [hf'_val x h]; exact (hzero ⟨x.1, h⟩).mp hx
    · simp only [f', h, ↓reduceDIte]
  have hf'_ne : ∀ x : S', x.1 ≠ 0 → x.1 ∈ S := fun x hx =>
    (Finset.mem_insert.mp x.2).resolve_left hx
  have hinj : Function.Injective f' := by
    intro x y hxy
    apply Subtype.ext
    by_cases hx0 : x.1 = 0
    · by_cases hy0 : y.1 = 0
      · rw [hx0, hy0]
      · have hyS := hf'_ne y hy0
        rw [hf'_zero x hx0, hf'_val y hyS] at hxy
        exact absurd ((hzero ⟨y.1, hyS⟩).mpr hxy.symm) hy0
    · have hxS := hf'_ne x hx0
      by_cases hy0 : y.1 = 0
      · rw [hf'_zero y hy0, hf'_val x hxS] at hxy
        exact absurd ((hzero ⟨x.1, hxS⟩).mpr hxy) hx0
      · have hyS := hf'_ne y hy0
        rw [hf'_val x hxS, hf'_val y hyS] at hxy
        have hval := congrArg Subtype.val (hf.1 hxy)
        exact hval
  obtain ⟨π, hπ⟩ := homogeneous_eqStructure VecF2 S' f' ⟨hinj, fun _ R => PEmpty.elim R⟩
  have hπ0 : π.toEquiv 0 = 0 := by
    have h := hπ ⟨0, Finset.mem_insert_self 0 _⟩
    rw [hf'_zero _ rfl] at h
    exact h
  let π' : RelAut zeroRelStructure := ⟨π.toEquiv, fun {_} R v => by
    cases R
    change π.toEquiv (v 0) = 0 ↔ v 0 = 0
    exact ⟨fun h => π.toEquiv.injective (h.trans hπ0.symm), fun h => by rw [h]; exact hπ0⟩⟩
  refine ⟨π', fun a => ?_⟩
  have h := hπ ⟨a.1, Finset.mem_insert_of_mem a.2⟩
  rw [hf'_val _ a.2] at h
  exact h

/-- `(𝔽₂^(ℕ), zero)` has exact subsupports: pointwise stabilizers of finite sets intersect like
those of equality atoms. -/
theorem hasBoundedSubsupports_zeroRelStructure :
    HasBoundedSubsupports (RelAut zeroRelStructure) VecF2 := by
  classical
  refine ⟨id, fun U S => ⟨U ∩ S, Finset.inter_subset_right,
    Finset.card_le_card Finset.inter_subset_left, fun π hπ => ?_⟩⟩
  let ψ : RelAut zeroRelStructure →* Equiv.Perm VecF2 :=
    { toFun := fun σ => σ.toEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hψinj : Function.Injective ψ := fun σ₁ σ₂ h => RelAut.ext h
  set Kc := Subgroup.closure ({σ : RelAut zeroRelStructure | ∀ a ∈ U, σ • a = a} ∪
    {σ : RelAut zeroRelStructure | ∀ a ∈ S, σ • a = a})
  have hψπ : ψ π ∈ Subgroup.closure ({σ : Equiv.Perm VecF2 | ∀ a ∈ insert 0 U, σ • a = a} ∪
      {σ | ∀ a ∈ insert 0 S, σ • a = a}) := by
    apply DclSystem.mem_closure_fixing_perm
    intro a haU haS
    rcases Finset.mem_insert.mp haU with h0 | hU
    · rw [h0]; exact zeroAut_smul_zero π
    · rcases Finset.mem_insert.mp haS with h0 | hS
      · rw [h0]; exact zeroAut_smul_zero π
      · exact hπ a (Finset.mem_inter.mpr ⟨hU, hS⟩)
  have hle : Subgroup.closure ({σ : Equiv.Perm VecF2 | ∀ a ∈ insert 0 U, σ • a = a} ∪
      {σ | ∀ a ∈ insert 0 S, σ • a = a}) ≤ Kc.map ψ := by
    rw [Subgroup.closure_le]
    have hlift : ∀ σ : Equiv.Perm VecF2, σ 0 = 0 →
        ∃ σ' : RelAut zeroRelStructure, ψ σ' = σ ∧ ∀ a, σ' • a = σ a := fun σ hσ0 =>
      ⟨⟨σ, fun {_} R v => by
        cases R
        change σ (v 0) = 0 ↔ v 0 = 0
        exact ⟨fun h => σ.injective (h.trans hσ0.symm), fun h => by rw [h]; exact hσ0⟩⟩,
        rfl, fun _ => rfl⟩
    rintro σ (hσ | hσ)
    · obtain ⟨σ', hσ'ψ, hσ'a⟩ := hlift σ (hσ 0 (Finset.mem_insert_self 0 U))
      refine ⟨σ', Subgroup.subset_closure (Or.inl fun a ha => ?_), hσ'ψ⟩
      rw [hσ'a]
      exact hσ a (Finset.mem_insert_of_mem ha)
    · obtain ⟨σ', hσ'ψ, hσ'a⟩ := hlift σ (hσ 0 (Finset.mem_insert_self 0 S))
      refine ⟨σ', Subgroup.subset_closure (Or.inr fun a ha => ?_), hσ'ψ⟩
      rw [hσ'a]
      exact hσ a (Finset.mem_insert_of_mem ha)
  obtain ⟨σ, hσK, hσπ⟩ := Subgroup.mem_map.mp (hle hψπ)
  rw [← hψinj hσπ]
  exact hσK

/-- Pigeonhole on the two variables `{curr, r₀}` of a one-register guard. -/
theorem oneReg_var_pigeonhole (a b c : Option (Fin 1)) : a = b ∨ a = c ∨ b = c := by
  revert a b c
  decide

theorem vecF2_add_eq_left_iff (p q : VecF2) : p + q = p ↔ q = 0 := by
  constructor
  · intro h
    rw [← VecF2.add_cancel_left p q, h, VecF2.add_self_vec]
  · intro h
    rw [h, add_zero]

theorem vecF2_add_eq_right_iff (p q : VecF2) : p + q = q ↔ p = 0 := by
  rw [add_comm]; exact vecF2_add_eq_left_iff q p

/-- **One-register guards over `(𝔽₂^(ℕ), +, 0)` only see zero tests.** Every quantifier-free
`VecF2Sig`-formula over `{curr, r₀}` is invariant under all permutations fixing `0`. -/
theorem evalTotal_zeroAut_oneReg (π : RelAut zeroRelStructure) (reg : Fin 1 → VecF2) (x : VecF2)
    (φ : QFFormula VecF2Sig 1) :
    QFFormula.evalTotal vecF2Structure (π • reg) (π • x) φ ↔
      QFFormula.evalTotal vecF2Structure reg x φ := by
  have hvar : ∀ w, QFFormula.evalVar (π • reg) (π • x) w = π • QFFormula.evalVar reg x w := by
    intro w; cases w <;> rfl
  induction φ with
  | top | bot => rfl
  | eq u v =>
    change (QFFormula.evalVar (π • reg) (π • x) u = QFFormula.evalVar (π • reg) (π • x) v) ↔
      (QFFormula.evalVar reg x u = QFFormula.evalVar reg x v)
    rw [hvar u, hvar v]
    exact (MulAction.injective π).eq_iff
  | rel R args =>
    cases R with
    | zero =>
      change QFFormula.evalVar (π • reg) (π • x) (args 0) = 0 ↔
        QFFormula.evalVar reg x (args 0) = 0
      rw [hvar]
      exact zeroAut_smul_eq_zero_iff π _
    | add =>
      change QFFormula.evalVar (π • reg) (π • x) (args 0) +
          QFFormula.evalVar (π • reg) (π • x) (args 1) =
          QFFormula.evalVar (π • reg) (π • x) (args 2) ↔
        QFFormula.evalVar reg x (args 0) + QFFormula.evalVar reg x (args 1) =
          QFFormula.evalVar reg x (args 2)
      rw [hvar, hvar, hvar]
      rcases oneReg_var_pigeonhole (args 0) (args 1) (args 2) with h | h | h
      · rw [h, VecF2.add_self_vec, VecF2.add_self_vec, eq_comm, zeroAut_smul_eq_zero_iff,
          eq_comm]
      · rw [h, vecF2_add_eq_left_iff, vecF2_add_eq_left_iff, zeroAut_smul_eq_zero_iff]
      · rw [h, vecF2_add_eq_right_iff, vecF2_add_eq_right_iff, zeroAut_smul_eq_zero_iff]
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

theorem evalPartial_zeroAut_oneReg (π : RelAut zeroRelStructure) (a : Fin 1 → Option VecF2)
    (x : VecF2) (φ : QFFormula VecF2Sig 1) :
    QFFormula.evalPartial vecF2Structure (π • a) (π • x) φ ↔
      QFFormula.evalPartial vecF2Structure a x φ := by
  have hdef : (∀ i ∈ φ.usedRegs, ((π • a) i).isSome) ↔ (∀ i ∈ φ.usedRegs, (a i).isSome) := by
    refine forall₂_congr fun i _ => ?_
    change ((a i).map (π • ·)).isSome ↔ (a i).isSome
    cases a i <;> simp
  have hget : (fun i => ((π • a) i).getD (π • x)) = π • (fun i => (a i).getD x) := by
    funext i
    change ((a i).map (π • ·)).getD (π • x) = π • (a i).getD x
    cases a i <;> rfl
  simp only [QFFormula.evalPartial, hdef, hget, evalTotal_zeroAut_oneReg]

variable {S Q : Type*}

theorem step_zeroAut_oneReg (A : RegisterAutomaton vecF2Structure S Q 1)
    (π : RelAut zeroRelStructure) {c c' : Config Q VecF2 1} {p : S × VecF2} :
    A.Step (π • c) (actLetter π p) (π • c') ↔ A.Step c p c' := by
  constructor
  · rintro ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩
    refine ⟨t, ht, hsrc, hlab, hdst, (evalPartial_zeroAut_oneReg π c.regs p.2 t.guard).mp hguard,
      ?_⟩
    have h1 : π • c'.regs = π • Config.update c.regs t.store p.2 := by
      change π • c'.regs = Config.update (π • c.regs) t.store (π • p.2) at hregs
      rwa [Config.update_smul] at hregs
    exact MulAction.injective π h1
  · rintro ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩
    refine ⟨t, ht, hsrc, hlab, hdst, (evalPartial_zeroAut_oneReg π c.regs p.2 t.guard).mpr hguard,
      ?_⟩
    change π • c'.regs = Config.update (π • c.regs) t.store (π • p.2)
    rw [hregs, Config.update_smul]

theorem run_zeroAut_oneReg (A : RegisterAutomaton vecF2Structure S Q 1)
    (π : RelAut zeroRelStructure) {c c' : Config Q VecF2 1} {w : List (S × VecF2)}
    (h : A.Run c w c') : A.Run (π • c) (actWord π w) (π • c') := by
  induction h with
  | nil _ => exact .nil _
  | cons hs _ ih => exact .cons ((step_zeroAut_oneReg A π).mpr hs) ih

/-- The language of a one-register store-only automaton over `(𝔽₂^(ℕ), +, 0)` is invariant under
every permutation of `𝔽₂^(ℕ)` fixing `0`. -/
theorem language_equivariant_zeroAut_oneReg (A : RegisterAutomaton vecF2Structure S Q 1) :
    IsEquivariantLang (RelAut zeroRelStructure) A.language := by
  rw [isEquivariantLang_iff]
  have hfwd : ∀ (π : RelAut zeroRelStructure) (w : List (S × VecF2)),
      w ∈ A.language → actWord π w ∈ A.language := by
    intro π w hw
    rw [RegisterAutomaton.mem_language_iff] at hw ⊢
    obtain ⟨q₀, hq₀, c, hrun, hacc⟩ := hw
    refine ⟨q₀, hq₀, π • c, ?_, hacc⟩
    have h := run_zeroAut_oneReg A π hrun
    rwa [Config.smul_init] at h
  intro π w
  refine ⟨fun h => ?_, hfwd π w⟩
  have h' := hfwd π⁻¹ _ h
  rwa [actWord_inv_cancel] at h'

/-- Relabel the guards of a register automaton along a translation of quantifier-free formulas. -/
def RegisterAutomaton.mapGuards {Sig Sig' : ℕ → Type*} {Atom : Type*}
    {M : RelStructure Sig Atom} (M' : RelStructure Sig' Atom) {r : ℕ}
    (tr : QFFormula Sig r → QFFormula Sig' r) (A : RegisterAutomaton M S Q r) :
    RegisterAutomaton M' S Q r where
  init := A.init
  accept := A.accept
  rules := (fun t => (⟨t.src, t.label, tr t.guard, t.store, t.dst⟩ : TransitionRule Q S Sig' r)) ''
    A.rules
  rules_finite := A.rules_finite.image _

section MapGuards

variable {Sig Sig' : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
  {M' : RelStructure Sig' Atom} {r : ℕ} {tr : QFFormula Sig r → QFFormula Sig' r}

theorem RegisterAutomaton.step_mapGuards (A : RegisterAutomaton M S Q r)
    (htr : ∀ φ regs x, QFFormula.evalPartial M' regs x (tr φ) ↔ QFFormula.evalPartial M regs x φ)
    {c c' : Config Q Atom r} {p : S × Atom} :
    (A.mapGuards M' tr).Step c p c' ↔ A.Step c p c' := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, hguard, hregs⟩
    exact ⟨t, ht, hsrc, hlab, hdst, (htr _ _ _).mp hguard, hregs⟩
  · rintro ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩
    exact ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, (htr _ _ _).mpr hguard, hregs⟩

theorem RegisterAutomaton.run_mapGuards (A : RegisterAutomaton M S Q r)
    (htr : ∀ φ regs x, QFFormula.evalPartial M' regs x (tr φ) ↔ QFFormula.evalPartial M regs x φ)
    {c c' : Config Q Atom r} {w : List (S × Atom)} :
    (A.mapGuards M' tr).Run c w c' ↔ A.Run c w c' := by
  constructor
  · intro h
    induction h with
    | nil _ => exact .nil _
    | cons hs _ ih => exact .cons ((A.step_mapGuards htr).mp hs) ih
  · intro h
    induction h with
    | nil _ => exact .nil _
    | cons hs _ ih => exact .cons ((A.step_mapGuards htr).mpr hs) ih

theorem RegisterAutomaton.language_mapGuards (A : RegisterAutomaton M S Q r)
    (htr : ∀ φ regs x, QFFormula.evalPartial M' regs x (tr φ) ↔
      QFFormula.evalPartial M regs x φ) :
    (A.mapGuards M' tr).language = A.language := by
  ext w
  rw [RegisterAutomaton.mem_language_iff, RegisterAutomaton.mem_language_iff]
  exact exists_congr fun q₀ => and_congr_right fun _ => exists_congr fun c =>
    and_congr_left fun _ => A.run_mapGuards htr

theorem RegisterAutomaton.isDeterministic_mapGuards (A : RegisterAutomaton M S Q r)
    (hsat : ∀ φ ψ, QFFormula.Satisfiable M' (.and (tr φ) (tr ψ)) →
      QFFormula.Satisfiable M (.and φ ψ))
    (hA : A.IsDeterministic) : (A.mapGuards M' tr).IsDeterministic := by
  refine ⟨hA.1, ?_⟩
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hsrc hlab hsat'
  exact hA.2 t₁ ht₁ t₂ ht₂ hsrc hlab (hsat _ _ hsat')

end MapGuards

/-- Read a `ZeroSig` guard as a `VecF2Sig` guard (`zero ↦ zero`). -/
def liftZeroGuard {r : ℕ} : QFFormula ZeroSig r → QFFormula VecF2Sig r
  | .top => .top
  | .bot => .bot
  | .eq a b => .eq a b
  | .rel .zero args => .rel .zero args
  | .neg φ => .neg (liftZeroGuard φ)
  | .and φ ψ => .and (liftZeroGuard φ) (liftZeroGuard ψ)
  | .or φ ψ => .or (liftZeroGuard φ) (liftZeroGuard ψ)

theorem usedRegs_liftZeroGuard {r : ℕ} (φ : QFFormula ZeroSig r) :
    (liftZeroGuard φ).usedRegs = φ.usedRegs := by
  induction φ with
  | top | bot => rfl
  | eq a b => rfl
  | rel R args => cases R; rfl
  | neg φ ih => exact ih
  | and φ ψ ih₁ ih₂ =>
    change (liftZeroGuard φ).usedRegs ∪ (liftZeroGuard ψ).usedRegs = φ.usedRegs ∪ ψ.usedRegs
    rw [ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    change (liftZeroGuard φ).usedRegs ∪ (liftZeroGuard ψ).usedRegs = φ.usedRegs ∪ ψ.usedRegs
    rw [ih₁, ih₂]

theorem evalTotal_liftZeroGuard {r : ℕ} (reg : Fin r → VecF2) (x : VecF2)
    (φ : QFFormula ZeroSig r) :
    QFFormula.evalTotal vecF2Structure reg x (liftZeroGuard φ) ↔
      QFFormula.evalTotal zeroRelStructure reg x φ := by
  induction φ with
  | top | bot => rfl
  | eq a b => rfl
  | rel R args => cases R; rfl
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

theorem evalPartial_liftZeroGuard {r : ℕ} (φ : QFFormula ZeroSig r) (regs : Fin r → Option VecF2)
    (x : VecF2) :
    QFFormula.evalPartial vecF2Structure regs x (liftZeroGuard φ) ↔
      QFFormula.evalPartial zeroRelStructure regs x φ := by
  simp only [QFFormula.evalPartial, usedRegs_liftZeroGuard, evalTotal_liftZeroGuard]

/-- **One-register store-only determinization over `(𝔽₂^(ℕ), +, 0)`.** If `L` is recognized by a
one-register store-only NRA `A` and `Lᶜ` by any store-only NRA `B` over `(𝔽₂^(ℕ), +, 0)`, then `L`
is recognized by a deterministic store-only register automaton over `(𝔽₂^(ℕ), +, 0)`. -/
theorem dra_of_oneReg_nra_and_coNra_vecF2 [Finite S] [Finite Q] {Q₂ : Type*} [Finite Q₂]
    {r₂ : ℕ} (A : RegisterAutomaton vecF2Structure S Q 1)
    (B : RegisterAutomaton vecF2Structure S Q₂ r₂) (hcompl : B.language = A.languageᶜ) :
    IsDRARecognizable vecF2Structure A.language := by
  have hOrb := hasAtMostOrbits_nerodeClass_of_complementary_nras_vecF2 A B hcompl
  have hL' : IsEquivariantLang (RelAut zeroRelStructure) A.language :=
    language_equivariant_zeroAut_oneReg A
  let _ : MulAction VecF2Aut (DataNerodeClass A.language hL') :=
    MulAction.compHom _ zeroAutHom
  let f : DataNerodeClass A.language A.language_equivariant → DataNerodeClass A.language hL' :=
    fun q => ⟨q.toNerode⟩
  have hf : ∀ (g : VecF2Aut) (q : DataNerodeClass A.language A.language_equivariant),
      f (g • q) = g • f q := by
    rintro g ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v => rfl
  have hOrb' : HasAtMostOrbits VecF2Aut (Set.univ : Set (DataNerodeClass A.language hL'))
      (vecF2NerodeOrbitBound (Nat.card Q) 1 (Nat.card Q₂) r₂) := by
    have h1 := hOrb.image hf
    rwa [Set.image_univ_of_surjective (fun q => ⟨⟨q.toNerode⟩, rfl⟩)] at h1
  have hOrbZ : HasAtMostOrbits (RelAut zeroRelStructure)
      (Set.univ : Set (DataNerodeClass A.language hL'))
      (vecF2NerodeOrbitBound (Nat.card Q) 1 (Nat.card Q₂) r₂) :=
    hasAtMostOrbits_of_monoidHom zeroAutHom hOrb'
  have hOF : OrbitFinite (RelAut zeroRelStructure) VecF2
      (Set.univ : Set (DataNerodeClass A.language hL')) :=
    (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr ⟨_, hOrbZ⟩
  obtain ⟨r, hr, Q', hQ', D, hdet, hDL⟩ :=
    (draRecognizable_iff_orbitFinite_nerodeClass_of_homogeneous homogeneous_zeroRelStructure
      hasBoundedSubsupports_zeroRelStructure hL').mpr hOF
  refine ⟨r, hr, Q', hQ', D.mapGuards vecF2Structure liftZeroGuard,
    D.isDeterministic_mapGuards (fun φ ψ ⟨reg, x, h₁, h₂⟩ =>
      ⟨reg, x, (evalTotal_liftZeroGuard reg x φ).mp h₁, (evalTotal_liftZeroGuard reg x ψ).mp h₂⟩)
      hdet, ?_⟩
  rw [D.language_mapGuards fun φ regs x => evalPartial_liftZeroGuard φ regs x, hDL]

/-- Both one-register case: `1-NRA ∩ co-1-NRA ⊆ DRA` over `(𝔽₂^(ℕ), +, 0)`. -/
theorem dra_of_oneReg_nra_and_coOneReg_nra_vecF2 [Finite S] {L : Language (S × VecF2)}
    (hL : IsOneNRARecognizable vecF2Structure L) (hLc : IsOneNRARecognizable vecF2Structure Lᶜ) :
    IsDRARecognizable vecF2Structure L ∧ IsDRARecognizable vecF2Structure Lᶜ := by
  obtain ⟨Q₁, _, A, hAL⟩ := hL
  obtain ⟨Q₂, _, B, hBL⟩ := hLc
  subst hAL
  have h := dra_of_oneReg_nra_and_coNra_vecF2 A B hBL
  exact ⟨h, h.compl⟩

end OneRegister

/-! ### Sum-free words are invisible to store-only automata -/

section SumFree

variable {S Q : Type*} {r : ℕ}

/-- A data word over `𝔽₂^(ℕ)` is *sum-free* when its atoms are nonzero and pairwise distinct and no
atom is the sum of two distinct atoms of the word. -/
def IsSumFreeWord (w : List (S × VecF2)) : Prop :=
  (0 : VecF2) ∉ wordAtoms w ∧ (w.map Prod.snd).Nodup ∧
    ∀ a ∈ wordAtoms w, ∀ b ∈ wordAtoms w, ∀ c ∈ wordAtoms w, a ≠ b → a + b ≠ c

/-- A partial bijection `R` between two sum-free sets of nonzero atoms. -/
def SumFreeCorr (R : VecF2 → VecF2 → Prop) : Prop :=
  (∀ a b b', R a b → R a b' → b = b') ∧ (∀ a a' b, R a b → R a' b → a = a') ∧
    (∀ a b, R a b → a ≠ 0 ∧ b ≠ 0) ∧
    ∀ a₁ b₁ a₂ b₂ a₃ b₃, R a₁ b₁ → R a₂ b₂ → R a₃ b₃ → a₁ ≠ a₂ → a₁ + a₂ ≠ a₃ ∧ b₁ + b₂ ≠ b₃

theorem evalTotal_sumFree {R : VecF2 → VecF2 → Prop} (hR : SumFreeCorr R)
    {reg reg' : Fin r → VecF2} {x x' : VecF2} (hreg : ∀ i, R (reg i) (reg' i)) (hx : R x x')
    (φ : QFFormula VecF2Sig r) :
    QFFormula.evalTotal vecF2Structure reg x φ ↔ QFFormula.evalTotal vecF2Structure reg' x' φ := by
  have hvar : ∀ w, R (QFFormula.evalVar reg x w) (QFFormula.evalVar reg' x' w) := by
    intro w
    cases w with
    | none => exact hx
    | some i => exact hreg i
  have heq : ∀ a b a' b', R a a' → R b b' → (a = b ↔ a' = b') := fun a b a' b' ha hb =>
    ⟨fun h => hR.1 a a' b' ha (h ▸ hb), fun h => hR.2.1 a b a' ha (h ▸ hb)⟩
  induction φ with
  | top | bot => rfl
  | eq u v => exact heq _ _ _ _ (hvar u) (hvar v)
  | rel R' args =>
    cases R' with
    | zero =>
      change QFFormula.evalVar reg x (args 0) = 0 ↔ QFFormula.evalVar reg' x' (args 0) = 0
      have h := hR.2.2.1 _ _ (hvar (args 0))
      exact ⟨fun h0 => absurd h0 h.1, fun h0 => absurd h0 h.2⟩
    | add =>
      change QFFormula.evalVar reg x (args 0) + QFFormula.evalVar reg x (args 1) =
          QFFormula.evalVar reg x (args 2) ↔
        QFFormula.evalVar reg' x' (args 0) + QFFormula.evalVar reg' x' (args 1) =
          QFFormula.evalVar reg' x' (args 2)
      have h0 := hvar (args 0)
      have h1 := hvar (args 1)
      have h2 := hvar (args 2)
      by_cases h01 : QFFormula.evalVar reg x (args 0) = QFFormula.evalVar reg x (args 1)
      · have h01' := (heq _ _ _ _ h0 h1).mp h01
        rw [h01, h01', VecF2.add_self_vec, VecF2.add_self_vec]
        have hn := hR.2.2.1 _ _ h2
        exact ⟨fun h => absurd h.symm hn.1, fun h => absurd h.symm hn.2⟩
      · have hsf := hR.2.2.2 _ _ _ _ _ _ h0 h1 h2 h01
        exact ⟨fun h => absurd h hsf.1, fun h => absurd h hsf.2⟩
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- Two register cells correspond under `R`: both empty, or both filled with related atoms. -/
def RegCorr (R : VecF2 → VecF2 → Prop) (o o' : Option VecF2) : Prop :=
  (o = none ∧ o' = none) ∨ ∃ a b, o = some a ∧ o' = some b ∧ R a b

/-- **Sum-free blindness of guards.** Under a sum-free correspondence of atoms, every guard of a
store-only automaton over `(𝔽₂^(ℕ), +, 0)` has the same truth value on corresponding register
valuations and inputs. -/
theorem evalPartial_indep_of_sumFree_vecF2 {R : VecF2 → VecF2 → Prop} (hR : SumFreeCorr R)
    {regs regs' : Fin r → Option VecF2} {x x' : VecF2}
    (hregs : ∀ i, RegCorr R (regs i) (regs' i)) (hx : R x x') (φ : QFFormula VecF2Sig r) :
    QFFormula.evalPartial vecF2Structure regs x φ ↔
      QFFormula.evalPartial vecF2Structure regs' x' φ := by
  have hsome : ∀ i, (regs i).isSome ↔ (regs' i).isSome := by
    intro i
    rcases hregs i with ⟨h1, h2⟩ | ⟨a, b, h1, h2, -⟩ <;> simp [h1, h2]
  have hget : ∀ i, R ((regs i).getD x) ((regs' i).getD x') := by
    intro i
    rcases hregs i with ⟨h1, h2⟩ | ⟨a, b, h1, h2, hab⟩
    · rw [h1, h2]; exact hx
    · rw [h1, h2]; exact hab
  unfold QFFormula.evalPartial
  rw [evalTotal_sumFree hR hget hx φ]
  exact and_congr_left' (forall₂_congr fun i _ => hsome i)

/-- Two configurations correspond under `R`: same control state, corresponding registers. -/
def ConfigCorr (R : VecF2 → VecF2 → Prop) (c c' : Config Q VecF2 r) : Prop :=
  c.state = c'.state ∧ ∀ i, RegCorr R (c.regs i) (c'.regs i)

theorem regCorr_update {R : VecF2 → VecF2 → Prop} {a a' : Fin r → Option VecF2}
    (h : ∀ i, RegCorr R (a i) (a' i)) (st : Option (Fin r)) {x x' : VecF2} (hx : R x x') :
    ∀ i, RegCorr R (Config.update a st x i) (Config.update a' st x' i) := by
  intro i
  cases st with
  | none => exact h i
  | some j =>
    change RegCorr R (Function.update a j (some x) i) (Function.update a' j (some x') i)
    rw [Function.update_apply, Function.update_apply]
    split_ifs with hij
    · exact Or.inr ⟨x, x', rfl, rfl, hx⟩
    · exact h i

/-- Runs transfer along a sum-free correspondence of input words with equal labels. -/
theorem run_transfer_of_sumFree_vecF2 {R : VecF2 → VecF2 → Prop} (hR : SumFreeCorr R)
    (A : RegisterAutomaton vecF2Structure S Q r) {c d : Config Q VecF2 r}
    {w : List (S × VecF2)} (h : A.Run c w d) :
    ∀ {c' : Config Q VecF2 r} {w' : List (S × VecF2)}, ConfigCorr R c c' →
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧ R p.2 p'.2) w w' →
      ∃ d', A.Run c' w' d' ∧ ConfigCorr R d d' := by
  induction h with
  | nil c =>
    intro c' w' hcc hw
    cases hw
    exact ⟨c', .nil _, hcc⟩
  | @cons c c₁ c₂ p w hs _ ih =>
    intro c' w' hcc hw
    cases hw with
    | @cons _ p' _ w'' hpp hrest =>
      obtain ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩ := hs
      let c₁' : Config Q VecF2 r := ⟨t.dst, Config.update c'.regs t.store p'.2⟩
      have hstep : A.Step c' p' c₁' := ⟨t, ht, hsrc.trans hcc.1, hlab.trans hpp.1, rfl,
        (evalPartial_indep_of_sumFree_vecF2 hR hcc.2 hpp.2 t.guard).mp hguard, rfl⟩
      have hcorr₁ : ConfigCorr R c₁ c₁' :=
        ⟨hdst.symm, by rw [hregs]; exact regCorr_update hcc.2 t.store hpp.2⟩
      obtain ⟨d', hrun, hdd⟩ := ih hcorr₁ hrest
      exact ⟨d', .cons hstep hrun, hdd⟩

theorem forall₂_zip_of_map_fst {w w' : List (S × VecF2)}
    (h : w.map Prod.fst = w'.map Prod.fst) :
    List.Forall₂ (fun p p' => p.1 = p'.1 ∧ (p.2, p'.2) ∈ (w.map Prod.snd).zip (w'.map Prod.snd))
      w w' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => exact .nil
    | cons p' w' => simp at h
  | cons p w ih =>
    cases w' with
    | nil => simp at h
    | cons p' w' =>
      simp only [List.map_cons, List.cons.injEq] at h
      refine .cons ⟨h.1, by simp⟩ ((ih h.2).imp fun q q' hq => ⟨hq.1, ?_⟩)
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]
      exact Or.inr hq.2

theorem zip_functional {l l' : List VecF2} (hl : l.Nodup) {a b b' : VecF2}
    (h₁ : (a, b) ∈ l.zip l') (h₂ : (a, b') ∈ l.zip l') : b = b' := by
  induction l generalizing l' with
  | nil => simp at h₁
  | cons x l ih =>
    cases l' with
    | nil => simp at h₁
    | cons y l' =>
      rw [List.zip_cons_cons, List.mem_cons] at h₁ h₂
      have hx : x ∉ l := (List.nodup_cons.mp hl).1
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · rw [(Prod.mk.inj h₁).2, (Prod.mk.inj h₂).2]
      · exact absurd ((Prod.mk.inj h₁).1 ▸ (List.of_mem_zip h₂).1) hx
      · exact absurd ((Prod.mk.inj h₂).1 ▸ (List.of_mem_zip h₁).1) hx
      · exact ih (List.nodup_cons.mp hl).2 h₁ h₂

theorem zip_injective {l l' : List VecF2} (hl' : l'.Nodup) {a a' b : VecF2}
    (h₁ : (a, b) ∈ l.zip l') (h₂ : (a', b) ∈ l.zip l') : a = a' := by
  induction l' generalizing l with
  | nil => simp at h₁
  | cons y l' ih =>
    cases l with
    | nil => simp at h₁
    | cons x l =>
      rw [List.zip_cons_cons, List.mem_cons] at h₁ h₂
      have hy : y ∉ l' := (List.nodup_cons.mp hl').1
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1]
      · exact absurd ((Prod.mk.inj h₁).2 ▸ (List.of_mem_zip h₂).2) hy
      · exact absurd ((Prod.mk.inj h₂).2 ▸ (List.of_mem_zip h₁).2) hy
      · exact ih (List.nodup_cons.mp hl').2 h₁ h₂

theorem sumFreeCorr_zip {w w' : List (S × VecF2)} (hw : IsSumFreeWord w)
    (hw' : IsSumFreeWord w') :
    SumFreeCorr fun a b => (a, b) ∈ (w.map Prod.snd).zip (w'.map Prod.snd) := by
  have hmem : ∀ {a b : VecF2}, (a, b) ∈ (w.map Prod.snd).zip (w'.map Prod.snd) →
      a ∈ wordAtoms w ∧ b ∈ wordAtoms w' := fun h =>
    ⟨List.mem_toFinset.mpr (List.of_mem_zip h).1, List.mem_toFinset.mpr (List.of_mem_zip h).2⟩
  refine ⟨fun a b b' h₁ h₂ => zip_functional hw.2.1 h₁ h₂,
    fun a a' b h₁ h₂ => zip_injective hw'.2.1 h₁ h₂,
    fun a b h => ⟨fun h0 => hw.1 (h0 ▸ (hmem h).1), fun h0 => hw'.1 (h0 ▸ (hmem h).2)⟩, ?_⟩
  intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃ hne
  refine ⟨hw.2.2 _ (hmem h₁).1 _ (hmem h₂).1 _ (hmem h₃).1 hne, ?_⟩
  have hne' : b₁ ≠ b₂ := fun hb => hne (zip_injective hw'.2.1 h₁ (hb ▸ h₂))
  exact hw'.2.2 _ (hmem h₁).2 _ (hmem h₂).2 _ (hmem h₃).2 hne'

/-- **Sum-free blindness of store-only automata.** Two sum-free data words with the same label
sequence are accepted or rejected together by every store-only register automaton over
`(𝔽₂^(ℕ), +, 0)`. -/
theorem mem_language_iff_of_sumFree_vecF2 (A : RegisterAutomaton vecF2Structure S Q r)
    {w w' : List (S × VecF2)} (hw : IsSumFreeWord w) (hw' : IsSumFreeWord w')
    (hlab : w.map Prod.fst = w'.map Prod.fst) : w ∈ A.language ↔ w' ∈ A.language := by
  have hdir : ∀ {u u' : List (S × VecF2)}, IsSumFreeWord u → IsSumFreeWord u' →
      u.map Prod.fst = u'.map Prod.fst → u ∈ A.language → u' ∈ A.language := by
    intro u u' hu hu' hl h
    rw [RegisterAutomaton.mem_language_iff] at h ⊢
    obtain ⟨q₀, hq₀, d, hrun, hacc⟩ := h
    have hinit : ConfigCorr (fun a b => (a, b) ∈ (u.map Prod.snd).zip (u'.map Prod.snd))
        (Config.init q₀ : Config Q VecF2 r) (Config.init q₀) :=
      ⟨rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨d', hrun', hdd⟩ := run_transfer_of_sumFree_vecF2 (sumFreeCorr_zip hu hu') A hrun
      hinit (forall₂_zip_of_map_fst hl)
    exact ⟨q₀, hq₀, d', hrun', hdd.1 ▸ hacc⟩
  exact ⟨hdir hw hw' hlab, hdir hw' hw hlab.symm⟩

end SumFree

end Cslib.Automata.Register
