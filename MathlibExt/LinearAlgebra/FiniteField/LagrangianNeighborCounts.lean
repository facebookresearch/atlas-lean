/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Enumerative.SubspaceCount
import Mathlib.Data.SetLike.Fintype
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring

/-!
# Neighbors of a Lagrangian relative to a second Lagrangian

A neighbor meets the given Lagrangian in a unique hyperplane. The Lagrangians through a fixed
hyperplane form a projective line, with one distinguished member determined by the reference
Lagrangian. Its intersection with the reference is one dimension larger than all the others.
-/

namespace LinearMap.BilinForm.SymplecticNeighbors

open Module Submodule MathlibExt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
private noncomputable abbrev dim (T : Submodule K V) := finrank K T
private def geom (q n : ℕ) := ∑ j ∈ Finset.range n, q ^ j

private theorem gauss_hyp (q r : ℕ) : gaussBinom q (r + 1) r = geom q (r + 1) := by
  induction r with
  | zero => simp [geom]
  | succ r ih => rw [gaussBinom_succ_succ, gaussBinom_self, mul_one, ih, geom, geom,
      Finset.sum_range_succ _ (r + 1)]

private theorem geom_add (q i s : ℕ) : geom q (i + s) = geom q i + q ^ i * geom q s := by
  simp [geom, Finset.sum_range_add, pow_add, Finset.mul_sum]

/-- Count intermediate subspaces by first working inside the upper space, then quotienting. -/
private theorem between_card [Finite K] (H W : Submodule K V) (hHW : H ≤ W) {k : ℕ}
    (hk : dim H ≤ k) : Nat.card {A : Submodule K V // H ≤ A ∧ A ≤ W ∧ dim A = k} =
      gaussBinom (Nat.card K) (dim W - dim H) (k - dim H) := by
  let T := H.submoduleOf W
  have ht : finrank K T = dim H := (submoduleOfEquivOfLe hHW).finrank_eq
  let e := W.mapIic
  have hd (A : Submodule K W) : dim (e A).val = finrank K A := W.finrank_map_subtype_eq _
  have hle (A : Submodule K W) : H ≤ (e A).val ↔ T ≤ A := by
    have he : e T = ⟨H, hHW⟩ := Subtype.ext (by
      change (H.submoduleOf W).map W.subtype = H
      rw [map_subtype_submoduleOf, inf_eq_left.mpr hHW])
    change ((⟨H, hHW⟩ : Set.Iic W) ≤ e A) ↔ _
    rw [← he, e.le_iff_le]
  let f : {A : Submodule K V // H ≤ A ∧ A ≤ W ∧ dim A = k} ≃
      {A : Submodule K W // T ≤ A ∧ finrank K A = k} := {
    toFun := fun A => ⟨e.symm ⟨A.val, A.prop.2.1⟩, (hle _).mp (by simpa using A.prop.1),
      (hd _).symm.trans (by simpa using A.prop.2.2)⟩
    invFun := fun A => ⟨(e A.val).val, (hle _).mpr A.prop.1, (e A.val).prop,
      (hd _).trans A.prop.2⟩
    left_inv := fun A => Subtype.ext (congrArg (fun X : Set.Iic W => X.val)
      (e.apply_symm_apply ⟨A.val, A.prop.2.1⟩))
    right_inv := fun A => Subtype.ext (e.symm_apply_apply _) }
  let b := T.comapMkQRelIso.toEquiv
  have hdim (P : Set.Ici T) : finrank K (b.symm P) + finrank K T = finrank K P.val := by
    have he := (quotientQuotientEquivQuotient T P.val P.prop).finrank_eq
    have h₁ := (P.val.map T.mkQ).finrank_quotient_add_finrank
    have h₂ := T.finrank_quotient_add_finrank
    have h₃ := P.val.finrank_quotient_add_finrank
    change finrank K (P.val.map T.mkQ) + _ = _; omega
  let u : {A : Submodule K W // T ≤ A ∧ finrank K A = k} ≃
      {A : Set.Ici T // finrank K A.val = k} := {
    toFun := fun A => ⟨⟨A.val, A.prop.1⟩, A.prop.2⟩
    invFun := fun A => ⟨A.val.val, A.val.prop, A.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let v := b.symm.subtypeEquiv (p := fun P : Set.Ici T => finrank K P.val = k)
    (q := fun A : Submodule K (W ⧸ T) => finrank K A = k - dim H)
    (fun P => by have := hdim P; omega)
  rw [Nat.card_congr ((f.trans u).trans v), card_submodule_finrank_eq_gaussBinom]
  have hq := T.finrank_quotient_add_finrank
  change finrank K (W ⧸ T) + finrank K T = dim W at hq
  rw [show finrank K (W ⧸ T) = dim W - dim H by omega]

variable {B : LinearMap.BilinForm K V} {D : ℕ}

private theorem lag_dim (hN : B.Nondegenerate) (hd : finrank K V = 2 * D) {W : Submodule K V}
    (hW : B.IsLagrangian W) : dim W = D := by
  have := ((isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq hN).mp hW).2
  change finrank K W = D; omega

private abbrev Hyper (W : Submodule K V) (D : ℕ) := {H : Submodule K V // H ≤ W ∧ dim H + 1 = D}
private abbrev Pencil (B : LinearMap.BilinForm K V) (H : Submodule K V) :=
  {Z : Submodule K V // B.IsLagrangian Z ∧ H ≤ Z}

/-- A one-dimensional extension of H inside its perpendicular is totally isotropic. -/
private theorem lift_lag (ha : B.IsAlt) (hN : B.Nondegenerate) (hd : finrank K V = 2 * D)
    {H Z : Submodule K V} (hH : dim H + 1 = D) (hHZ : H ≤ Z) (hz : Z ≤ B.orthogonal H)
    (hZ : dim Z = D) : B.IsLagrangian Z := by
  have hn : ¬Z ≤ H := fun h => by have := finrank_mono h; change dim Z ≤ dim H at this; omega
  obtain ⟨v, hv, hout⟩ := Set.not_subset.mp hn
  have he : H ⊔ K ∙ v = Z := eq_of_le_of_finrank_eq
    (sup_le hHZ ((span_singleton_le_iff_mem ..).mpr hv)) (by
      rw [finrank_sup_span_singleton hout]; exact hH.trans hZ.symm)
  apply (isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq hN).mpr
  refine ⟨?_, by change 2 * dim Z = _; omega⟩
  have decomp {x : V} (hx : x ∈ Z) : ∃ u ∈ H, ∃ a : K, u + a • v = x := by
    rw [← he] at hx; obtain ⟨u, hu, w, hw, h⟩ := mem_sup.mp hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw; exact ⟨u, hu, a, h⟩
  apply isTotallyIsotropic_iff.mpr; intro x hx y hy
  obtain ⟨u, hu, a, rfl⟩ := decomp hx; obtain ⟨w, hw, b, rfl⟩ := decomp hy
  have hvw : B v w = 0 := ha.isRefl _ _ (hz hv _ hw)
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hz (hHZ hw) _ hu,
    hz hv _ hu, hvw, ha.self_eq_zero]

private theorem pencil_card [Finite K] (ha : B.IsAlt) (hN : B.Nondegenerate)
    (hd : finrank K V = 2 * D) {W : Submodule K V} (hW : B.IsLagrangian W) (H : Hyper W D) :
    Nat.card (Pencil B H.val) = Nat.card K + 1 := by
  have hi : H.val ≤ B.orthogonal H.val := H.prop.1.trans
    (hW.isTotallyIsotropic.trans (B.orthogonal_le H.prop.1))
  have hH := H.prop.2
  let e := Equiv.subtypeEquivRight (fun Z : Submodule K V => show
      (B.IsLagrangian Z ∧ H.val ≤ Z) ↔ (H.val ≤ Z ∧ Z ≤ B.orthogonal H.val ∧ dim Z = D) from
    ⟨fun h => ⟨h.2, h.1.isTotallyIsotropic.trans (B.orthogonal_le h.2), lag_dim hN hd h.1⟩,
     fun h => ⟨lift_lag ha hN hd hH h.1 h.2.1 h.2.2, h.1⟩⟩)
  rw [Nat.card_congr e, between_card _ _ hi (by omega)]
  have hperp := finrank_orthogonal hN H.val
  change dim (B.orthogonal H.val) = finrank K V - dim H.val at hperp
  rw [show dim (B.orthogonal H.val) - dim H.val = 2 by omega, show D - dim H.val = 1 by omega]
  simp [gaussBinom_succ_succ, Nat.add_comm]

private theorem key_member (ha : B.IsAlt) (hN : B.Nondegenerate) (hd : finrank K V = 2 * D)
    {U W : Submodule K V} (hU : B.IsLagrangian U) (hW : B.IsLagrangian W) (H : Hyper W D) :
    ∃ key : Pencil B H.val, ∀ Z : Pencil B H.val, dim (U ⊓ Z.val : Submodule K V) =
      if Z = key then dim (U ⊓ H.val : Submodule K V) + 1 else dim (U ⊓ H.val : Submodule K V) := by
  classical
  let J := U ⊓ B.orthogonal H.val
  have hperp : B.orthogonal (U ⊔ H.val) = J := by
    calc
      _ = B.orthogonal U ⊓ B.orthogonal H.val := Submodule.orthogonalBilin_sup _ _
      _ = _ := by rw [show B.orthogonal U = U from hU]
  have hHi : H.val ≤ B.orthogonal H.val := H.prop.1.trans
    (hW.isTotallyIsotropic.trans (B.orthogonal_le H.prop.1))
  have hmeet : H.val ⊓ J = U ⊓ H.val := by
    dsimp only [J]; rw [← inf_assoc, inf_comm H.val U, inf_eq_left.mpr (inf_le_right.trans hHi)]
  have hJ : dim J = dim (U ⊓ H.val : Submodule K V) + 1 := by
    have h₁ := finrank_orthogonal hN (U ⊔ H.val)
    rw [hperp, hd] at h₁
    have h₂ := U.finrank_sup_add_finrank_inf_eq H.val
    have h₃ := (U ⊔ H.val : Submodule K V).finrank_le
    have h₄ := lag_dim hN hd hU; have h₅ := H.prop.2
    dsimp only [dim] at *; omega
  let Z₀ := H.val ⊔ J
  have hZ : dim Z₀ = D := by
    have h := H.val.finrank_sup_add_finrank_inf_eq J
    rw [hmeet] at h; have := H.prop.2; change dim H.val + 1 = D at this
    change dim Z₀ + dim (U ⊓ H.val : Submodule K V) = dim H.val + dim J at h; omega
  let key : Pencil B H.val := ⟨Z₀, lift_lag ha hN hd H.prop.2 le_sup_left
    (sup_le hHi (show J ≤ B.orthogonal H.val from inf_le_right)) hZ, le_sup_left⟩
  refine ⟨key, fun Z => ?_⟩
  have hz : U ⊓ Z.val ≤ J := inf_le_inf_left _ (Z.prop.1.isTotallyIsotropic.trans
    (B.orthogonal_le Z.prop.2))
  by_cases he : Z = key
  · subst Z; rw [ite_eq_left rfl, show U ⊓ key.val = J from le_antisymm hz
      (le_inf (show J ≤ U from inf_le_left) le_sup_right), hJ]
  · rw [ite_eq_right he]
    have hlt : U ⊓ Z.val < J := lt_of_le_of_ne hz (by
      intro eq
      have le : Z₀ ≤ Z.val := sup_le Z.prop.2 (eq ▸ inf_le_right)
      exact he (Subtype.ext (eq_of_le_of_finrank_eq le
        (hZ.trans (lag_dim hN hd Z.prop.1).symm)).symm))
    have low := finrank_mono (inf_le_inf_left U Z.prop.2)
    have high := finrank_lt_finrank_of_lt hlt
    change dim (U ⊓ Z.val : Submodule K V) < dim J at high
    exact le_antisymm (by omega) low

private theorem hyper_card [Finite K] {W S : Submodule K V} (hw : dim W = D) (hs : S ≤ W) :
    Nat.card {H : Hyper W D // S ≤ H.val} = geom (Nat.card K) (D - dim S) := by
  classical
  have hle := (finrank_mono hs).trans hw.le
  by_cases hlt : dim S < D
  · let e : {H : Hyper W D // S ≤ H.val} ≃
        {H : Submodule K V // S ≤ H ∧ H ≤ W ∧ dim H = D - 1} := {
      toFun := fun H => ⟨H.val.val, H.prop, H.val.prop.1, by have := H.val.prop.2; omega⟩
      invFun := fun H => ⟨⟨H.val, H.prop.2.1, by have := H.prop.2.2; omega⟩, H.prop.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e, between_card _ _ hs (by omega), hw]
    rw [show D - dim S = (D - 1 - dim S) + 1 by omega, gauss_hyp]
  · have : IsEmpty {H : Hyper W D // S ≤ H.val} := ⟨fun H => by
      have x := finrank_mono H.prop; have y := H.val.prop.2
      change dim S ≤ dim H.val.val at x; omega⟩
    rw [Nat.card_of_isEmpty, Nat.sub_eq_zero_of_le (by omega)]; simp [geom]

open scoped Classical in
private theorem contains_split {U W : Submodule K V} (hw : dim W = D) (H : Hyper W D) :
    if U ⊓ W ≤ H.val then dim (U ⊓ H.val : Submodule K V) = dim (U ⊓ W : Submodule K V)
    else dim (U ⊓ H.val : Submodule K V) + 1 = dim (U ⊓ W : Submodule K V) := by
  let S := U ⊓ W
  have he : S ⊓ H.val = U ⊓ H.val := by rw [inf_assoc, inf_eq_right.mpr H.prop.1]
  split_ifs with h
  · change S ≤ H.val at h; rw [← he, inf_eq_left.mpr h]
  · have hlt : H.val < H.val ⊔ S :=
      lt_of_le_of_ne le_sup_left (fun eq => h (sup_eq_left.mp eq.symm))
    have hlo := finrank_lt_finrank_of_lt hlt
    have hhi := finrank_mono (sup_le H.prop.1 (show S ≤ W from inf_le_right))
    have hdim := S.finrank_sup_add_finrank_inf_eq H.val
    rw [he, sup_comm] at hdim
    have := H.prop.2; change dim (U ⊓ H.val : Submodule K V) + 1 = dim S
    dsimp only [dim] at *; omega

private def neighborEquiv (hN : B.Nondegenerate) (hd : finrank K V = 2 * D)
    {W : Submodule K V} (hW : B.IsLagrangian W) (p : Submodule K V → Prop) :
    {Z : Submodule K V // B.IsLagrangian Z ∧ dim (W ⊓ Z : Submodule K V) + 1 = D ∧ p Z} ≃
      Σ H : Hyper W D, {Z : Pencil B H.val // Z.val ≠ W ∧ p Z.val} := by
  have hw := lag_dim hN hd hW
  have meet (H : Hyper W D) (Z : Pencil B H.val) (hne : Z.val ≠ W) : W ⊓ Z.val = H.val := by
    have inc := le_inf H.prop.1 Z.prop.2
    have hlt : W ⊓ Z.val < W := lt_of_le_of_ne inf_le_left (fun eq => hne (eq_of_le_of_finrank_eq
      (inf_eq_left.mp eq) (hw.trans (lag_dim hN hd Z.prop.1).symm)).symm)
    have h₁ := finrank_lt_finrank_of_lt hlt; have h₂ := H.prop.2
    exact (eq_of_le_of_finrank_le inc (by dsimp only [dim] at *; omega)).symm
  let pack (Z : {Z : Submodule K V //
      B.IsLagrangian Z ∧ dim (W ⊓ Z : Submodule K V) + 1 = D ∧ p Z}) :
      Σ H : Hyper W D, {Z : Pencil B H.val // Z.val ≠ W ∧ p Z.val} :=
    ⟨⟨W ⊓ Z.val, inf_le_left, Z.prop.2.1⟩, ⟨Z.val, Z.prop.1, inf_le_right⟩, by
      intro eq; have he := Z.prop.2.1; rw [eq, inf_idem] at he; omega, Z.prop.2.2⟩
  let unpack (x : Σ H : Hyper W D, {Z : Pencil B H.val // Z.val ≠ W ∧ p Z.val}) :=
    (⟨x.2.val.val, x.2.val.prop.1, by rw [meet _ _ x.2.prop.1]; exact x.1.prop.2, x.2.prop.2⟩ :
      {Z : Submodule K V // B.IsLagrangian Z ∧ dim (W ⊓ Z : Submodule K V) + 1 = D ∧ p Z})
  refine ⟨pack, unpack, fun _ => rfl, ?_⟩
  rintro ⟨⟨H, hH⟩, ⟨⟨Z, hz, hHZ⟩, hn, hp⟩⟩
  have eq := meet ⟨H, hH⟩ ⟨Z, hz, hHZ⟩ hn
  change W ⊓ Z = H at eq; subst H; rfl

private noncomputable def mark (P : Prop) : ℕ := open scoped Classical in if P then 1 else 0

private theorem sum_mark {X : Type*} [Fintype X] (p : X → Prop) :
    (∑ x : X, mark (p x)) = Nat.card {x // p x} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [mark]

private theorem puncture {X : Type*} [Finite X] (w : X) (p : X → Prop) :
    Nat.card {x // x ≠ w ∧ p x} + mark (p w) = Nat.card {x // p x} := by
  classical
  let _ := Fintype.ofFinite X
  rw [← sum_mark, ← sum_mark]
  have split (f : X → ℕ) := Finset.sum_erase_add Finset.univ f (Finset.mem_univ w)
  rw [← split (fun x => mark (x ≠ w ∧ p x)), ← split (fun x => mark (p x))]
  simp only [ne_self_iff_false, false_and, show mark False = 0 by simp [mark], add_zero]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]

private theorem fiber_add [Finite K] (ha : B.IsAlt) (hN : B.Nondegenerate)
    (hd : finrank K V = 2 * D) {U W : Submodule K V} (hU : B.IsLagrangian U)
    (hW : B.IsLagrangian W) (H : Hyper W D) (p : ℕ → Prop) :
    Nat.card {Z : Pencil B H.val // Z.val ≠ W ∧ p (dim (U ⊓ Z.val : Submodule K V))} +
        mark (p (dim (U ⊓ W : Submodule K V))) =
      mark (p (dim (U ⊓ H.val : Submodule K V) + 1)) + Nat.card K *
        mark (p (dim (U ⊓ H.val : Submodule K V))) := by
  classical
  let _ : Finite V := Module.finite_of_finite K
  let X := Pencil B H.val
  let _ := Fintype.ofFinite X
  let w : X := ⟨W, hW, H.prop.1⟩
  let t := dim (U ⊓ H.val : Submodule K V)
  let f (Z : X) := p (dim (U ⊓ Z.val : Submodule K V))
  have hcard := pencil_card ha hN hd hW H
  obtain ⟨z, hz⟩ := key_member ha hN hd hU hW H
  have eqv : Nat.card {Z : X // Z.val ≠ W ∧ f Z} = Nat.card {Z : X // Z ≠ w ∧ f Z} := by
    apply Nat.card_congr (Equiv.subtypeEquivRight _); intro x
    change (x.val ≠ w.val ∧ f x) ↔ (x ≠ w ∧ f x)
    exact and_congr_left fun _ => not_congr (@Subtype.ext_iff _ _ x w).symm
  rw [eqv, show mark (p (dim (U ⊓ W : Submodule K V))) = mark (f w) from rfl,
    puncture w f, ← sum_mark, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have high : f z ↔ p (t + 1) := by dsimp [f]; rw [hz, ite_eq_left rfl]
  have low (x : X) (hx : x ≠ z) : f x ↔ p t := by dsimp [f]; rw [hz, ite_eq_right hx]
  simp_rw [propext high]
  rw [Finset.sum_congr rfl (g := fun _ => mark (p t)) (fun x hx =>
    congrArg mark (propext (low x (Finset.ne_of_mem_erase hx))))]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_eq_nat_card, hcard, Nat.add_sub_cancel]; rfl

private theorem collect [Finite K] (ha : B.IsAlt) (hN : B.Nondegenerate)
    (hd : finrank K V = 2 * D) {U W : Submodule K V} (hU : B.IsLagrangian U)
    (hW : B.IsLagrangian W) (p : ℕ → Prop) (a b : ℕ)
    (good : let s := dim (U ⊓ W : Submodule K V)
            mark (p (s + 1)) + Nat.card K * mark (p s) = a + mark (p s))
    (bad : ∀ t, t + 1 = dim (U ⊓ W : Submodule K V) →
      mark (p (t + 1)) + Nat.card K * mark (p t) = b + mark (p (t + 1))) :
    let s := dim (U ⊓ W : Submodule K V)
    let i := D - s
    Nat.card {Z : Submodule K V // B.IsLagrangian Z ∧ dim (W ⊓ Z : Submodule K V) + 1 = D ∧
      p (dim (U ⊓ Z : Submodule K V))} = geom (Nat.card K) i * a + (Nat.card K) ^ i *
        geom (Nat.card K) s * b := by
  classical
  let _ : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite (Hyper W D)
  let S := U ⊓ W
  let s := dim S
  let i := D - s
  let q := Nat.card K
  have hw := lag_dim hN hd hW
  have hs : s ≤ D := (finrank_mono (show S ≤ W from inf_le_right)).trans hw.le
  have hall : Nat.card (Hyper W D) = geom q D := by
    have h := hyper_card (K := K) hw (show (⊥ : Submodule K V) ≤ W from bot_le)
    simpa [dim] using h
  have hgood : Nat.card {H : Hyper W D // S ≤ H.val} = geom q i := hyper_card hw inf_le_right
  have hbad : Nat.card {H : Hyper W D // ¬ S ≤ H.val} = q ^ i * geom q s := by
    change (({H : Hyper W D | S ≤ H.val} : Set _)ᶜ).ncard = _
    rw [Set.ncard_compl _ (Set.toFinite _), hall, show Set.ncard {H : Hyper W D | S ≤ H.val} = _
      from hgood, show D = i + s by dsimp [i]; omega, geom_add, Nat.add_sub_cancel_left]
  have hf (H : Hyper W D) : Nat.card {Z : Pencil B H.val // Z.val ≠ W ∧
      p (dim (U ⊓ Z.val : Submodule K V))} = if S ≤ H.val then a else b := by
    have hh := fiber_add ha hN hd hU hW H p
    have ht := contains_split (U := U) hw H
    by_cases h : S ≤ H.val
    · rw [ite_eq_left h] at ht ⊢; rw [ht, good] at hh
      exact Nat.add_right_cancel hh
    · rw [ite_eq_right h] at ht ⊢; rw [← ht, bad _ ht] at hh; exact Nat.add_right_cancel hh
  dsimp only
  rw [Nat.card_congr (neighborEquiv hN hd hW (fun Z => p (dim (U ⊓ Z : Submodule K V)))),
    Nat.card_sigma]; simp_rw [hf]; rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, Fintype.card_eq_nat_card]
  rw [hgood, hbad]; rfl

end LinearMap.BilinForm.SymplecticNeighbors

namespace LinearMap.BilinForm

open Module SymplecticNeighbors

/-- **One-step neighbor counts for symplectic Lagrangians.** Let $U,W$ be Lagrangians in a
$2D$-dimensional space over a finite field of order $q$ with a nondegenerate alternating form.
A neighbor $Z$ of $W$ is a Lagrangian that meets $W$ in a hyperplane. Put $s=\dim(U\cap W)$,
$i=D-s$ and $[j]_q=1+q+\cdots+q^{j-1}$, with $[0]_q=0$. Exactly $[i]_q$ neighbors meet $U$
in dimension $s + 1$, exactly $(q-1)[i]_q$ in dimension $s$, and exactly $q^{i+1}[D-i]_q$
in dimension $s-1$, the last count being zero if $s=0$. In total there are $q[D]_q$ neighbors.

Source: C. Worawannotai, *Dual polar graphs, the quantum algebra $U_q(\mathfrak{sl}_2)$, and
Leonard systems of dual $q$-Krawtchouk type*, Linear Algebra and its Applications 438 (2013),
no. 1, 443–497, [DOI](https://doi.org/10.1016/j.laa.2012.08.016), read in
[arXiv:1205.2144v1](https://arxiv.org/pdf/1205.2144v1#page=35), §16, Lemma 16.1 and
Corollary 16.2, p. 35. For type $C_D$ the parameter is $e=1$. Worawannotai attributes the
distance formula to Brouwer, Cohen and Neumaier [4, p. 276] and the intersection numbers in the
lemma to [4, Theorem 9.4.3]. Dimensions $D=0,1,2$, outside the standing assumption in §14, p. 27,
are proved here. -/
public theorem natCard_lagrangian_neighbors_by_intersection (K V : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {D : ℕ} (hd : finrank K V = 2 * D)
    (B : LinearMap.BilinForm K V) (ha : B.IsAlt) (hN : B.Nondegenerate) (U W : Submodule K V)
    (hU : B.IsLagrangian U) (hW : B.IsLagrangian W) :
    let q := Nat.card K
    let bracket (j : ℕ) := ∑ a ∈ Finset.range j, q ^ a
    let s := finrank K (U ⊓ W : Submodule K V)
    let i := D - s
    let adj (Z : Submodule K V) := B.IsLagrangian Z ∧ finrank K (W ⊓ Z : Submodule K V) + 1 = D
    let d (Z : Submodule K V) := finrank K (U ⊓ Z : Submodule K V)
    Nat.card {Z // adj Z ∧ d Z = s + 1} = bracket i ∧
      Nat.card {Z // adj Z ∧ d Z = s} = (q - 1) * bracket i ∧
      Nat.card {Z // adj Z ∧ d Z + 1 = s} = q ^ (i + 1) * bracket (D - i) ∧
      Nat.card {Z // adj Z} = q * bracket D := by
  classical
  let s := dim (U ⊓ W : Submodule K V)
  let i := D - s
  let q := Nat.card K
  have hs : s ≤ D := (Submodule.finrank_mono (inf_le_right : U ⊓ W ≤ W)).trans (lag_dim hN hd hW).le
  let adj (Z : Submodule K V) := B.IsLagrangian Z ∧ dim (W ⊓ Z : Submodule K V) + 1 = D
  have cnt (p : ℕ → Prop) (a b : ℕ)
      (hg : mark (p (s + 1)) + q * mark (p s) = a + mark (p s))
      (hb : ∀ t, t + 1 = s → mark (p (t + 1)) + q * mark (p t) = b + mark (p (t + 1))) :
      Nat.card {Z // adj Z ∧ p (dim (U ⊓ Z : Submodule K V))} =
        geom q i * a + q ^ i * geom q s * b := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => and_assoc))]
    exact collect ha hN hd hU hW p a b hg hb
  have hup := cnt (· = s + 1) 1 0 (by simp [mark]) (by
    intro t ht; simp [ht, mark, show t ≠ s + 1 by omega])
  have hm := cnt (· = s) (q - 1) 0 (by simp [mark]; have : 0 < q := Nat.card_pos; omega)
    (by intro t ht; simp [mark, ht, show t ≠ s by omega])
  have hdown := cnt (fun x => x + 1 = s) 0 q (by simp [mark, show s + 1 + 1 ≠ s by omega])
    (by intro t ht; simp [mark, ht])
  have all := cnt (fun _ => True) q q (by simp [mark, Nat.add_comm])
    (by intros; simp [mark, Nat.add_comm])
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Nat.card {Z // adj Z ∧ dim (U ⊓ Z : Submodule K V) = s + 1} = geom q i
    simpa only [mul_zero, mul_one, add_zero] using hup
  · change Nat.card {Z // adj Z ∧ dim (U ⊓ Z : Submodule K V) = s} = (q - 1) * geom q i
    simpa only [mul_zero, add_zero, Nat.mul_comm (geom q i) (q - 1)] using hm
  · change Nat.card {Z // adj Z ∧ dim (U ⊓ Z : Submodule K V) + 1 = s} =
      q ^ (i + 1) * geom q (D - i)
    rw [show D - i = s by dsimp [i]; omega]
    simpa only [mul_zero, zero_add, pow_succ, Nat.mul_right_comm] using hdown
  · change Nat.card {Z // adj Z} = q * geom q D
    simp only [and_true] at all
    rw [all, show D = i + s by dsimp [i]; omega, geom_add]
    ring

end LinearMap.BilinForm
