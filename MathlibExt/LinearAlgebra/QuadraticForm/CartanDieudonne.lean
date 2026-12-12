/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Cartan–Dieudonné theorem

Over a field in which `2` is invertible, every isometry of a finite-dimensional nondegenerate
quadratic space is a product of at most `dim V` hyperplane reflections along anisotropic
vectors, a product of `k` reflections has determinant `(-1) ^ k`, and `-id` needs exactly
`dim V` reflections. The proof is by induction on the dimension: an isometry fixing an
anisotropic vector `x` restricts to the orthogonal complement of `x`; one moving `x` to `σ x`
with `σ x - x` anisotropic becomes such an isometry after the reflection along `σ x - x`. The
remaining case cannot occur in dimension at most two; in higher dimension `σ - 1` squares to
zero there, so `σ` has determinant `1` and the dimension is even, and composing `σ` with one
reflection gives an isometry of the second kind.

## Main results

* `WantedExt.LinearAlgebra.CartanDieudonneWanted.cartan_dieudonne`
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.LinearAlgebra.CartanDieudonneWanted

universe u v

def IsReflectionProduct {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] (Q : QuadraticForm K V) (φ : V ≃ₗ[K] V) (k : ℕ) : Prop :=
  ∃ (u : Fin k → V) (f : Fin k → Module.Dual K V) (h : ∀ i, f i (u i) = 2),
    (∀ i, Q (u i) ≠ 0) ∧
    (∀ i v, f i v = 2 * QuadraticMap.associated (R := K) Q (u i) v / Q (u i)) ∧
    φ = List.foldl LinearEquiv.trans (LinearEquiv.refl K V)
      (List.ofFn fun i => Module.reflection (h i))


section Reflections

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]

open Module

private theorem assoc_self (Q : QuadraticForm K V) (x : V) :
    QuadraticMap.associated (R := K) Q x x = Q x :=
  QuadraticMap.associated_eq_self_apply K Q x

private theorem assoc_comm (Q : QuadraticForm K V) (x y : V) :
    QuadraticMap.associated (R := K) Q x y = QuadraticMap.associated (R := K) Q y x :=
  QuadraticMap.associated_isSymm K Q x y

private theorem Q_add (Q : QuadraticForm K V) (x y : V) :
    Q (x + y) = Q x + 2 * QuadraticMap.associated (R := K) Q x y + Q y := by
  rw [← assoc_self Q (x + y), ← assoc_self Q x, ← assoc_self Q y]
  simp only [map_add, LinearMap.add_apply]
  rw [assoc_comm Q y x]
  ring

private theorem Q_sub (Q : QuadraticForm K V) (x y : V) :
    Q (x - y) = Q x - 2 * QuadraticMap.associated (R := K) Q x y + Q y := by
  rw [← assoc_self Q (x - y), ← assoc_self Q x, ← assoc_self Q y]
  simp only [map_sub, LinearMap.sub_apply]
  rw [assoc_comm Q y x]
  ring

private theorem assoc_map (Q : QuadraticForm K V) {σ : Module.End K V}
    (hσ : ∀ v, Q (σ v) = Q v) (v w : V) :
    QuadraticMap.associated (R := K) Q (σ v) (σ w) = QuadraticMap.associated (R := K) Q v w := by
  rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, ← map_add, hσ, hσ, hσ]

/-- The reflection `v ↦ v - (2 B(u, v) / Q(u)) u` along `u`. -/
private noncomputable def refl (Q : QuadraticForm K V) (u : V) : Module.End K V :=
  Module.preReflection u ((2 / Q u) • QuadraticMap.associated (R := K) Q u)

private theorem refl_apply (Q : QuadraticForm K V) (u v : V) :
    refl Q u v = v - (2 / Q u * QuadraticMap.associated (R := K) Q u v) • u := by
  simp only [refl, Module.preReflection_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem refl_two (Q : QuadraticForm K V) {u : V} (hu : Q u ≠ 0) :
    ((2 / Q u) • QuadraticMap.associated (R := K) Q u) u = 2 := by
  rw [LinearMap.smul_apply, assoc_self, smul_eq_mul, div_mul_cancel₀ _ hu]

private theorem refl_self (Q : QuadraticForm K V) {u : V} (hu : Q u ≠ 0) : refl Q u u = -u :=
  Module.preReflection_apply_self (refl_two Q hu)

private theorem refl_of_ortho (Q : QuadraticForm K V) {u v : V}
    (h : QuadraticMap.associated (R := K) Q u v = 0) : refl Q u v = v := by
  rw [refl_apply, h, mul_zero, zero_smul, sub_zero]

private theorem refl_mul_self (Q : QuadraticForm K V) {u : V} (hu : Q u ≠ 0) :
    refl Q u * refl Q u = 1 :=
  LinearMap.ext fun v => Module.involutive_preReflection (refl_two Q hu) v

private theorem assoc_refl (Q : QuadraticForm K V) {u : V} (hu : Q u ≠ 0) (v w : V) :
    QuadraticMap.associated (R := K) Q (refl Q u v) (refl Q u w) =
      QuadraticMap.associated (R := K) Q v w := by
  rw [refl_apply, refl_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, assoc_self]
  rw [assoc_comm Q v u]
  field_simp
  ring

private theorem Q_refl (Q : QuadraticForm K V) {u : V} (hu : Q u ≠ 0) (v : V) :
    Q (refl Q u v) = Q v := by
  rw [← assoc_self, assoc_refl Q hu, assoc_self]

omit [Invertible (2 : K)] in
private theorem det_preReflection [FiniteDimensional K V] (x : V) (f : Module.Dual K V) :
    LinearMap.det (Module.preReflection x f) = 1 - f x := by
  let b := Module.finBasis K V
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b (Module.preReflection x f) =
      1 + Matrix.replicateCol (Fin 1) (fun i => -b.repr x i) *
        Matrix.replicateRow (Fin 1) (fun j => f (b j)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Module.preReflection_apply, Matrix.one_apply,
      Finsupp.single_apply, eq_comm, Matrix.mul_apply, mul_comm]
    ring
  rw [hM]
  refine (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) _ _).trans ?_
  simp only [dotProduct, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  congr 2
  conv_rhs => rw [← b.sum_repr x, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

private theorem det_refl [FiniteDimensional K V] (Q : QuadraticForm K V) {u : V} (hu : Q u ≠ 0) :
    LinearMap.det (refl Q u) = -1 := by
  rw [refl, det_preReflection, refl_two Q hu]
  norm_num

/-- The product `τ_{u₀} ∘ τ_{u₁} ∘ ⋯` of the reflections along the vectors of a list. -/
private noncomputable def prodR (Q : QuadraticForm K V) (l : List V) : Module.End K V :=
  (l.map (refl Q)).prod

private theorem prodR_nil (Q : QuadraticForm K V) : prodR Q [] = 1 := by simp [prodR]

private theorem prodR_cons (Q : QuadraticForm K V) (u : V) (l : List V) :
    prodR Q (u :: l) = refl Q u * prodR Q l := by simp [prodR]

private theorem Q_prodR (Q : QuadraticForm K V) {l : List V} (hl : ∀ u ∈ l, Q u ≠ 0) (v : V) :
    Q (prodR Q l v) = Q v := by
  induction l with
  | nil => simp [prodR_nil]
  | cons u l ih =>
    rw [prodR_cons, mul_apply_eq_comp, Q_refl Q (hl u List.mem_cons_self),
      ih fun w hw => hl w (List.mem_cons_of_mem u hw)]

private theorem det_prodR [FiniteDimensional K V] (Q : QuadraticForm K V) {l : List V}
    (hl : ∀ u ∈ l, Q u ≠ 0) : LinearMap.det (prodR Q l) = (-1) ^ l.length := by
  induction l with
  | nil => simp [prodR_nil]
  | cons u l ih =>
    rw [prodR_cons, map_mul, det_refl Q (hl u List.mem_cons_self),
      ih fun w hw => hl w (List.mem_cons_of_mem u hw), List.length_cons, pow_succ]
    ring

private theorem prodR_fix (Q : QuadraticForm K V) (l : List V) (v : V)
    (h : ∀ u ∈ l, QuadraticMap.associated (R := K) Q u v = 0) : prodR Q l v = v := by
  induction l with
  | nil => simp [prodR_nil]
  | cons u l ih =>
    rw [prodR_cons, mul_apply_eq_comp, ih fun w hw => h w (List.mem_cons_of_mem u hw),
      refl_of_ortho Q (h u List.mem_cons_self)]

omit [Invertible (2 : K)] in
private theorem foldl_trans_toLinearMap (l : List (V ≃ₗ[K] V)) (e : V ≃ₗ[K] V) :
    (l.foldl LinearEquiv.trans e).toLinearMap =
      (l.reverse.map LinearEquiv.toLinearMap).prod * e.toLinearMap := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_assoc]
    rfl

private theorem reflection_toLinearMap (Q : QuadraticForm K V) {u : V} {f : Module.Dual K V}
    (h : f u = 2) (hf : ∀ v, f v = 2 * QuadraticMap.associated (R := K) Q u v / Q u) :
    (Module.reflection h).toLinearMap = refl Q u := by
  ext v
  rw [LinearEquiv.coe_coe, Module.reflection_apply, refl_apply, hf, mul_div_right_comm]

private theorem foldl_reflections (Q : QuadraticForm K V) {k : ℕ} (u : Fin k → V)
    (f : Fin k → Module.Dual K V) (h : ∀ i, f i (u i) = 2)
    (hf : ∀ i v, f i v = 2 * QuadraticMap.associated (R := K) Q (u i) v / Q (u i)) :
    (List.foldl LinearEquiv.trans (LinearEquiv.refl K V)
        (List.ofFn fun i => Module.reflection (h i))).toLinearMap =
      prodR Q (List.ofFn u).reverse := by
  rw [foldl_trans_toLinearMap, prodR, List.map_reverse, List.map_reverse, List.map_ofFn,
    List.map_ofFn]
  have : (LinearEquiv.toLinearMap ∘ fun i => Module.reflection (h i)) = refl Q ∘ u :=
    funext fun i => reflection_toLinearMap Q (h i) (hf i)
  rw [this]
  exact mul_one _

private theorem exists_of_isReflectionProduct {Q : QuadraticForm K V} {φ : V ≃ₗ[K] V} {k : ℕ}
    (h : IsReflectionProduct Q φ k) :
    ∃ u : Fin k → V, (∀ i, Q (u i) ≠ 0) ∧ φ.toLinearMap = prodR Q (List.ofFn u).reverse := by
  obtain ⟨u, f, h, hQ, hf, rfl⟩ := h
  exact ⟨u, hQ, foldl_reflections Q u f h hf⟩

private theorem isReflectionProduct_of_list {Q : QuadraticForm K V} {φ : V ≃ₗ[K] V}
    (l : List V) (hl : ∀ u ∈ l, Q u ≠ 0) (hφ : φ.toLinearMap = prodR Q l) :
    IsReflectionProduct Q φ l.length := by
  have hlen : l.reverse.length = l.length := List.length_reverse
  rw [← hlen]
  have hmem : ∀ i : Fin l.reverse.length, l.reverse[i] ∈ l := fun i =>
    List.mem_reverse.mp (List.getElem_mem _)
  refine ⟨fun i => l.reverse[(i : ℕ)], fun i => (2 / Q l.reverse[(i : ℕ)]) •
      QuadraticMap.associated (R := K) Q l.reverse[(i : ℕ)], fun i => refl_two Q (hl _ (hmem i)),
      fun i => hl _ (hmem i),
      fun i v => by rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div], ?_⟩
  apply LinearEquiv.toLinearMap_injective
  rw [foldl_reflections (hf := fun i v => by
    rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div]), hφ, List.ofFn_getElem,
    List.reverse_reverse]

end Reflections


section Generation

variable {K : Type u} [Field K] [Invertible (2 : K)]

open Module

/-- The reflection bound in dimension `n`, for spaces in universe `v`. -/
private def Bound (K : Type u) [Field K] [Invertible (2 : K)] (n : ℕ) : Prop :=
  ∀ (W : Type v) [AddCommGroup W] [Module K W] [FiniteDimensional K W], finrank K W = n →
    ∀ Q : QuadraticForm K W, (QuadraticMap.associated (R := K) Q).SeparatingLeft →
    ∀ σ : Module.End K W, (∀ w, Q (σ w) = Q w) →
      ∃ l : List W, l.length ≤ n ∧ (∀ u ∈ l, Q u ≠ 0) ∧ σ = prodR Q l

variable {V : Type v} [AddCommGroup V] [Module K V]

private theorem two_ne_zero_K : (2 : K) ≠ 0 := Invertible.ne_zero 2

private theorem mem_orth_singleton (Q : QuadraticForm K V) (x v : V) :
    v ∈ LinearMap.BilinForm.orthogonal (QuadraticMap.associated (R := K) Q) (K ∙ x) ↔
      QuadraticMap.associated (R := K) Q x v = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h => h x (Submodule.mem_span_singleton_self x), fun h n hn => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hn
  rw [map_smul, LinearMap.smul_apply, h, smul_zero]

private theorem proj_ortho (Q : QuadraticForm K V) {x : V} (hx : Q x ≠ 0) (v : V) :
    QuadraticMap.associated (R := K) Q x
      (v - (QuadraticMap.associated (R := K) Q x v / Q x) • x) = 0 := by
  rw [map_sub, map_smul, smul_eq_mul, assoc_self, div_mul_cancel₀ _ hx, sub_self]

private theorem decomp (Q : QuadraticForm K V) (x v : V) :
    v = (QuadraticMap.associated (R := K) Q x v / Q x) • x +
      (v - (QuadraticMap.associated (R := K) Q x v / Q x) • x) := by
  abel

private theorem assoc_comp_subtype (Q : QuadraticForm K V) (W : Submodule K V) (w w' : W) :
    QuadraticMap.associated (R := K) (Q.comp W.subtype) w w' =
      QuadraticMap.associated (R := K) Q w w' := by
  simp only [QuadraticMap.associated_apply, QuadraticMap.comp_apply, Submodule.subtype_apply,
    Submodule.coe_add]

private theorem refl_subtype (Q : QuadraticForm K V) (W : Submodule K V) (u w : W) :
    refl Q (u : V) (w : V) = ((refl (Q.comp W.subtype) u w : W) : V) := by
  rw [refl_apply, refl_apply, assoc_comp_subtype]
  simp [QuadraticMap.comp_apply]

private theorem prodR_subtype (Q : QuadraticForm K V) (W : Submodule K V) (l : List W) (w : W) :
    prodR Q (l.map Subtype.val) w = ((prodR (Q.comp W.subtype) l w : W) : V) := by
  induction l with
  | nil => simp [prodR_nil]
  | cons u l ih =>
    rw [List.map_cons, prodR_cons, prodR_cons, mul_apply_eq_comp, mul_apply_eq_comp, ih,
      refl_subtype]

variable [FiniteDimensional K V]

private theorem finrank_add_finrank_orth {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (U : Submodule K V) :
    finrank K U +
      finrank K (LinearMap.BilinForm.orthogonal (QuadraticMap.associated (R := K) Q) U) =
      finrank K V := by
  have := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := QuadraticMap.associated (R := K) Q) U
  rwa [LinearMap.separatingLeft_iff_ker_eq_bot.mp hQ, inf_bot_eq, finrank_bot, add_zero] at this

private theorem two_mul_finrank_le {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (U : Submodule K V)
    (hU : ∀ z ∈ U, Q z = 0) : 2 * finrank K U ≤ finrank K V := by
  have hle : U ≤ LinearMap.BilinForm.orthogonal (QuadraticMap.associated (R := K) Q) U := by
    intro a ha
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro b hb
    have h1 := Q_add Q b a
    rw [hU _ (U.add_mem hb ha), hU b hb, hU a ha] at h1
    have : 2 * QuadraticMap.associated (R := K) Q b a = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero_K
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_add_finrank_orth hQ U
  omega

private theorem exists_aniso {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (hV : 0 < finrank K V) :
    ∃ x, Q x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hV
  exact hv (hQ v fun y => by
    rw [QuadraticMap.associated_apply, hcon, hcon, hcon, sub_zero, sub_zero, smul_zero])

private theorem exists_aniso_ortho {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (hn : 3 ≤ finrank K V)
    {y : V} (hy : y ≠ 0) : ∃ z, Q z ≠ 0 ∧ QuadraticMap.associated (R := K) Q y z = 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := two_mul_finrank_le hQ _ (fun z hz => by
    by_contra hQz
    exact hcon z hQz ((mem_orth_singleton Q y z).mp hz))
  have h2 := finrank_add_finrank_orth hQ (K ∙ y)
  rw [finrank_span_singleton hy] at h2
  omega

private theorem case_fixed {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft)
    (hIH : Bound.{u, v} K (finrank K V - 1)) {σ : Module.End K V} (hσ : ∀ v, Q (σ v) = Q v)
    {x : V} (hx : Q x ≠ 0) (hσx : σ x = x) :
    ∃ l : List V, l.length ≤ finrank K V - 1 ∧ (∀ u ∈ l, Q u ≠ 0) ∧ σ = prodR Q l := by
  let W := LinearMap.BilinForm.orthogonal (QuadraticMap.associated (R := K) Q) (K ∙ x)
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, QuadraticMap.map_zero])
  have hdim : finrank K W = finrank K V - 1 := by
    have : finrank K (K ∙ x) + finrank K W = finrank K V := finrank_add_finrank_orth hQ (K ∙ x)
    rw [finrank_span_singleton hx0] at this
    omega
  have hmaps : ∀ w ∈ W, σ w ∈ W := by
    intro w hw
    rw [mem_orth_singleton] at hw ⊢
    rw [← hσx, assoc_map Q hσ, hw]
  let σ' : Module.End K W := σ.restrict hmaps
  have hσ' : ∀ w, (Q.comp W.subtype) (σ' w) = (Q.comp W.subtype) w := fun w => by
    simp only [QuadraticMap.comp_apply, Submodule.subtype_apply, σ', LinearMap.coe_restrict_apply,
      hσ]
  have hQ' : (QuadraticMap.associated (R := K) (Q.comp W.subtype)).SeparatingLeft := by
    intro w hw
    refine Subtype.ext (hQ _ fun v => ?_)
    have hwx : QuadraticMap.associated (R := K) Q w x = 0 := by
      rw [assoc_comm]; exact (mem_orth_singleton Q x w).mp w.2
    have hp := (mem_orth_singleton Q x _).mpr (proj_ortho Q hx v)
    have := hw ⟨_, hp⟩
    rw [assoc_comp_subtype] at this
    rw [decomp Q x v, map_add, map_smul, hwx, smul_zero, zero_add]
    exact this
  obtain ⟨l', hlen, hl', hσl'⟩ := hIH W hdim (Q.comp W.subtype) hQ' σ' hσ'
  refine ⟨l'.map Subtype.val, by simpa using hlen, ?_, ?_⟩
  · intro u hu
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    exact hl' u' hu'
  · have hfix : prodR Q (l'.map Subtype.val) x = x := prodR_fix Q _ x (by
      intro u hu
      obtain ⟨u', -, rfl⟩ := List.mem_map.mp hu
      rw [assoc_comm]
      exact (mem_orth_singleton Q x _).mp u'.2)
    ext v
    have hp := (mem_orth_singleton Q x _).mpr (proj_ortho Q hx v)
    have h1 : σ (v - (QuadraticMap.associated (R := K) Q x v / Q x) • x) =
        prodR Q (l'.map Subtype.val) (v - (QuadraticMap.associated (R := K) Q x v / Q x) • x) := by
      have : σ (v - (QuadraticMap.associated (R := K) Q x v / Q x) • x) = (σ' ⟨_, hp⟩ : V) := rfl
      rw [this, hσl', ← prodR_subtype]
    conv_lhs => rw [decomp Q x v]
    conv_rhs => rw [decomp Q x v]
    rw [map_add, map_add, map_smul, map_smul, hσx, hfix, h1]

private theorem case_moved {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft)
    (hIH : Bound.{u, v} K (finrank K V - 1)) {σ : Module.End K V} (hσ : ∀ v, Q (σ v) = Q v)
    {x : V} (hx : Q x ≠ 0) (hd : Q (σ x - x) ≠ 0) :
    ∃ l : List V, l.length ≤ finrank K V ∧ (∀ u ∈ l, Q u ≠ 0) ∧ σ = prodR Q l := by
  have key : refl Q (σ x - x) (σ x) = x := by
    have hB : 2 * QuadraticMap.associated (R := K) Q (σ x - x) (σ x) = Q (σ x - x) := by
      rw [Q_sub, hσ, map_sub, LinearMap.sub_apply, assoc_self, hσ, assoc_comm Q x (σ x)]
      ring
    have hc : 2 / Q (σ x - x) * QuadraticMap.associated (R := K) Q (σ x - x) (σ x) = 1 := by
      field_simp
      linear_combination hB
    rw [refl_apply, hc, one_smul, sub_sub_cancel]
  have hσ2 : ∀ v, Q ((refl Q (σ x - x) * σ) v) = Q v := fun v => by
    rw [mul_apply_eq_comp, Q_refl Q hd, hσ]
  obtain ⟨l, hlen, hl, hσl⟩ :=
    case_fixed hQ hIH hσ2 hx (by rw [mul_apply_eq_comp, key])
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, QuadraticMap.map_zero])
  have hpos : 0 < finrank K V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x, hx0⟩
  refine ⟨(σ x - x) :: l, by simp; omega, ?_, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hd
    · exact hl w hw
  · rw [prodR_cons, ← hσl, ← mul_assoc, refl_mul_self Q hd, one_mul]

/-- In the remaining case, the displacement `σ v - v` of every vector is isotropic. -/
private theorem hard_Q_sub {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (hn : 3 ≤ finrank K V)
    {σ : Module.End K V} (hh : ∀ x, Q x ≠ 0 → Q (σ x - x) = 0) (y : V) :
    Q (σ y - y) = 0 := by
  by_cases hy : Q y ≠ 0
  · exact hh y hy
  push Not at hy
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨z, hz, hyz⟩ := exists_aniso_ortho hQ hn hy0
  have h1 : Q (y + z) ≠ 0 := by rw [Q_add, hy, hyz]; simpa using hz
  have h2 : Q (y - z) ≠ 0 := by rw [Q_sub, hy, hyz]; simpa using hz
  have e1 := hh _ h1
  have e2 := hh _ h2
  have e3 := hh _ hz
  rw [map_add σ, show σ y + σ z - (y + z) = (σ y - y) + (σ z - z) by abel, Q_add] at e1
  rw [map_sub σ, show σ y - σ z - (y - z) = (σ y - y) - (σ z - z) by abel, Q_sub] at e2
  have : 2 * Q (σ y - y) = 0 := by linear_combination e1 + e2 - 2 * e3
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero_K

omit [FiniteDimensional K V] in
private theorem hard_assoc {Q : QuadraticForm K V} {σ : Module.End K V}
    (hs : ∀ y, Q (σ y - y) = 0) (a b : V) :
    QuadraticMap.associated (R := K) Q (σ a - a) (σ b - b) = 0 := by
  have e := hs (a + b)
  rw [map_add σ, show σ a + σ b - (a + b) = (σ a - a) + (σ b - b) by abel, Q_add, hs a, hs b] at e
  have : 2 * QuadraticMap.associated (R := K) Q (σ a - a) (σ b - b) = 0 := by
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero_K

omit [FiniteDimensional K V] in
private theorem hard_sq {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) {σ : Module.End K V}
    (hσ : ∀ v, Q (σ v) = Q v) (hs : ∀ y, Q (σ y - y) = 0) (y : V) :
    σ (σ y - y) - (σ y - y) = 0 := by
  apply hQ
  intro a
  rw [assoc_comm]
  have i1 := hard_assoc hs a y
  have i2 := hard_assoc hs a (σ y - y)
  have i3 := assoc_map Q hσ a (σ y - y)
  generalize σ y - y = w at i1 i2 i3 ⊢
  simp only [map_sub, LinearMap.sub_apply] at i1 i2 ⊢
  linear_combination -i2 + i3 - i1

private theorem hard_det {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) {σ : Module.End K V}
    (hσ : ∀ v, Q (σ v) = Q v) (hs : ∀ y, Q (σ y - y) = 0) : LinearMap.det σ = 1 := by
  have hnil : IsNilpotent (1 - σ) := by
    refine ⟨2, LinearMap.ext fun y => ?_⟩
    have h := hard_sq hQ hσ hs y
    rw [map_sub σ] at h
    have e : ((1 - σ) ^ 2 : Module.End K V) y = σ (σ y) - σ y - (σ y - y) := by
      simp only [pow_two, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub]
      abel
    rw [e, h, LinearMap.zero_apply]
  have he := LinearMap.eval_charpoly (1 - σ) (1 : K)
  rw [hnil.charpoly_eq_X_pow_finrank] at he
  simpa using he.symm

private theorem hard_even {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) {σ : Module.End K V}
    (hs : ∀ y, Q (σ y - y) = 0) (hfix : ∀ x, Q x ≠ 0 → σ x ≠ x) : Even (finrank K V) := by
  have hr := LinearMap.finrank_range_add_finrank_ker (σ - 1)
  have h1 := two_mul_finrank_le hQ (LinearMap.range (σ - 1)) (by
    rintro _ ⟨y, rfl⟩
    simpa using hs y)
  have h2 := two_mul_finrank_le hQ (LinearMap.ker (σ - 1)) (by
    intro z hz
    by_contra hz'
    apply hfix z hz'
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hz
    exact hz)
  exact ⟨finrank K (LinearMap.range (σ - 1)), by omega⟩

private theorem hard_small {Q : QuadraticForm K V}
    (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) (hn : finrank K V ≤ 2)
    {σ : Module.End K V} (hσ : ∀ v, Q (σ v) = Q v) {x : V} (hx : Q x ≠ 0) (hσx : σ x ≠ x)
    (hiso : Q (σ x - x) = 0) : False := by
  have hw0 : σ x - x ≠ 0 := sub_ne_zero.mpr hσx
  have hxw : QuadraticMap.associated (R := K) Q x (σ x - x) = 0 := by
    have e := hiso
    rw [Q_sub, hσ] at e
    rw [map_sub, assoc_self, assoc_comm Q x (σ x)]
    have : 2 * (QuadraticMap.associated (R := K) Q (σ x) x - Q x) = 0 := by
      linear_combination -e
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero_K
  let W := LinearMap.BilinForm.orthogonal (QuadraticMap.associated (R := K) Q) (K ∙ x)
  have hwW : σ x - x ∈ W := (mem_orth_singleton Q x _).mpr hxw
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, QuadraticMap.map_zero])
  have hdim : finrank K W + 1 = finrank K V := by
    have : finrank K (K ∙ x) + finrank K W = finrank K V := finrank_add_finrank_orth hQ (K ∙ x)
    rw [finrank_span_singleton hx0] at this
    omega
  have hle : K ∙ (σ x - x) ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr hwW
  have heq : K ∙ (σ x - x) = W :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hw0]; omega)
  apply hw0
  apply hQ
  intro v
  have hp : v - (QuadraticMap.associated (R := K) Q x v / Q x) • x ∈ W :=
    (mem_orth_singleton Q x _).mpr (proj_ortho Q hx v)
  rw [← heq] at hp
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp
  rw [decomp Q x v, map_add, map_smul, ← ha, map_smul, assoc_comm Q (σ x - x) x, hxw,
    assoc_self, hiso]
  simp

private theorem bound_succ (n : ℕ) (ih : ∀ m < n, Bound.{u, v} K m) : Bound.{u, v} K n := by
  intro V _ _ _ hn Q hQ σ hσ
  subst hn
  rcases Nat.eq_zero_or_pos (finrank K V) with h0 | hpos
  · refine ⟨[], by simp, by simp, ?_⟩
    have : Subsingleton V := Module.finrank_zero_iff.mp h0
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  have hIH := ih _ (Nat.sub_lt hpos one_pos)
  by_cases hA : ∃ x, Q x ≠ 0 ∧ σ x = x
  · obtain ⟨x, hx, hσx⟩ := hA
    obtain ⟨l, hl, hl', hσl⟩ := case_fixed hQ hIH hσ hx hσx
    exact ⟨l, by omega, hl', hσl⟩
  by_cases hB : ∃ x, Q x ≠ 0 ∧ Q (σ x - x) ≠ 0
  · obtain ⟨x, hx, hd⟩ := hB
    exact case_moved hQ hIH hσ hx hd
  push Not at hA hB
  obtain ⟨x0, hx0⟩ := exists_aniso hQ hpos
  by_cases hsmall : finrank K V ≤ 2
  · exact (hard_small hQ hsmall hσ hx0 (hA x0 hx0) (hB x0 hx0)).elim
  push Not at hsmall
  have hs := hard_Q_sub hQ hsmall hB
  have hdet := hard_det hQ hσ hs
  have heven := hard_even hQ hs hA
  -- compose with one reflection to leave the remaining case
  set σ₂ := refl Q x0 * σ with hσ₂
  have hσ₂Q : ∀ v, Q (σ₂ v) = Q v := fun v => by rw [hσ₂, mul_apply_eq_comp, Q_refl Q hx0, hσ]
  have hdet₂ : LinearMap.det σ₂ = -1 := by rw [hσ₂, map_mul, det_refl Q hx0, hdet, mul_one]
  have hnot : ∃ x, Q x ≠ 0 ∧ Q (σ₂ x - x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hard_det hQ hσ₂Q (hard_Q_sub hQ hsmall hcon)
    rw [hdet₂] at h1
    have : (2 : K) = 0 := by linear_combination -h1
    exact two_ne_zero_K this
  obtain ⟨x, hx, hd⟩ := hnot
  obtain ⟨l, hl, hl', hσl⟩ := case_moved hQ hIH hσ₂Q hx hd
  have hlen : l.length ≠ finrank K V := by
    intro h
    have := det_prodR Q hl'
    rw [← hσl, hdet₂, h, heven.neg_one_pow] at this
    have : (2 : K) = 0 := by linear_combination -this
    exact two_ne_zero_K this
  refine ⟨x0 :: l, by simp; omega, ?_, ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hx0
    · exact hl' w hw
  · rw [prodR_cons, ← hσl, hσ₂, ← mul_assoc, refl_mul_self Q hx0, one_mul]

private theorem bound (n : ℕ) : Bound.{u, v} K n :=
  Nat.strong_induction_on n fun n ih => bound_succ n ih

end Generation


section Main

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [Invertible (2 : K)]

open Module

private theorem det_of_isReflectionProduct [FiniteDimensional K V] {Q : QuadraticForm K V}
    {φ : V ≃ₗ[K] V} {k : ℕ} (hk : IsReflectionProduct Q φ k) :
    LinearMap.det φ.toLinearMap = (-1) ^ k := by
  obtain ⟨u', hu', hφ⟩ := exists_of_isReflectionProduct hk
  rw [hφ, det_prodR Q (fun w hw => ?_)]
  · simp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hw)
    exact hu' i

private theorem prodR_basis {n : ℕ} (Q : QuadraticForm K V) (b : Fin n → V)
    (hQb : ∀ i, Q (b i) ≠ 0)
    (hb : ∀ i j, i ≠ j → QuadraticMap.associated (R := K) Q (b i) (b j) = 0)
    (L : List (Fin n)) (hL : L.Nodup) (j : Fin n) :
    prodR Q (L.map b) (b j) = if j ∈ L then -b j else b j := by
  induction L with
  | nil => simp [prodR_nil]
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, prodR_cons, mul_apply_eq_comp, ih hL.2]
    by_cases hij : i = j
    · subst hij
      simp [hL.1, refl_self Q (hQb i)]
    · have hji : j ≠ i := Ne.symm hij
      have hr : refl Q (b i) (b j) = b j := refl_of_ortho Q (hb i j hij)
      by_cases hjL : j ∈ L
      · simp [hjL, hji, map_neg, hr]
      · simp [hjL, hji, hr]

end Main

/-- **Cartan–Dieudonné theorem.** Over a field `K` in which `2` is invertible
(i.e. of characteristic different from `2`), every isometry `φ` of a
finite-dimensional nondegenerate quadratic space `(V, Q)` is a product of at most
`n = dim V` hyperplane reflections along anisotropic vectors, with `det φ = (-1)^k`
for a product of `k` reflections. Hence `φ` has determinant `1` if and only if it is
a product of an even number of hyperplane reflections. The bound `k ≤ n` is sharp,
attained by `-id`, which is the product of the `n` reflections along any ordered
orthogonal basis.

Source: É. Cartan, *Leçons sur la théorie des spineurs*, Hermann, 1938 (English translation:
*The Theory of Spinors*, Dover, 1981).

Source: J. Dieudonné, *Sur les groupes classiques*, Hermann, 1948.

Source: T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics
67, AMS, 2005, Ch. 1, <https://doi.org/10.1090/gsm/067>.

Source: W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen
Wissenschaften 270, Springer, 1985, Ch. 1, <https://doi.org/10.1007/978-3-642-69971-9>.
The four assertions above are proved here. -/
public theorem cartan_dieudonne {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Invertible (2 : K)]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.associated (R := K) Q).SeparatingLeft) :
    (∀ φ : Q.IsometryEquiv Q, ∃ k, k ≤ Module.finrank K V ∧
      IsReflectionProduct Q φ.toLinearEquiv k) ∧
    (∀ φ : Q.IsometryEquiv Q, ∀ k, IsReflectionProduct Q φ.toLinearEquiv k →
      LinearMap.det φ.toLinearEquiv.toLinearMap = (-1) ^ k) ∧
    (∀ φ : Q.IsometryEquiv Q, LinearMap.det φ.toLinearEquiv.toLinearMap = 1 ↔
      ∃ k, Even k ∧ k ≤ 2 * (Module.finrank K V / 2) ∧
        IsReflectionProduct Q φ.toLinearEquiv k) ∧
    ∃ ψ : Q.IsometryEquiv Q, ψ.toLinearEquiv.toLinearMap = -LinearMap.id ∧
      (∀ k, IsReflectionProduct Q ψ.toLinearEquiv k → Module.finrank K V ≤ k) ∧
      ∀ b : Module.Basis (Fin (Module.finrank K V)) K V,
        (∀ i j, i ≠ j → QuadraticMap.associated (R := K) Q (b i) (b j) = 0) →
        ∃ (f : Fin (Module.finrank K V) → Module.Dual K V)
          (h : ∀ i, f i (b i) = 2),
          (∀ i, Q (b i) ≠ 0) ∧
          (∀ i v, f i v =
            2 * QuadraticMap.associated (R := K) Q (b i) v / Q (b i)) ∧
          ψ.toLinearEquiv = List.foldl LinearEquiv.trans (LinearEquiv.refl K V)
            (List.ofFn fun i => Module.reflection (h i)) := by
  have part1 : ∀ φ : Q.IsometryEquiv Q, ∃ k, k ≤ Module.finrank K V ∧
      IsReflectionProduct Q φ.toLinearEquiv k := by
    intro φ
    obtain ⟨l, hl, hl', hσl⟩ := bound.{u, v} (K := K) (Module.finrank K V) V rfl Q hQ
      φ.toLinearEquiv.toLinearMap (fun v => φ.map_app v)
    exact ⟨l.length, hl, isReflectionProduct_of_list l hl' hσl⟩
  refine ⟨part1, fun φ k hk => det_of_isReflectionProduct hk, fun φ => ?_, ?_⟩
  · constructor
    · intro hdet
      obtain ⟨k, hk, hkR⟩ := part1 φ
      have hd := det_of_isReflectionProduct hkR
      rw [hdet] at hd
      have hev : Even k := by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · rw [h.neg_one_pow] at hd
          exact absurd (by linear_combination hd : (2 : K) = 0) two_ne_zero_K
      refine ⟨k, hev, ?_, hkR⟩
      obtain ⟨r, rfl⟩ := hev
      omega
    · rintro ⟨k, hev, -, hkR⟩
      rw [det_of_isReflectionProduct hkR, hev.neg_one_pow]
  · let ψ : Q.IsometryEquiv Q :=
      { LinearEquiv.neg K with map_app' := fun v => QuadraticMap.map_neg Q v }
    have hψ : ∀ v, ψ.toLinearEquiv.toLinearMap v = -v := fun v => rfl
    refine ⟨ψ, LinearMap.ext hψ, fun k hk => ?_, fun b hb => ?_⟩
    · obtain ⟨u', hu', hφ⟩ := exists_of_isReflectionProduct hk
      by_contra hlt
      push Not at hlt
      let Φ : V →ₗ[K] (Fin k → K) :=
        LinearMap.pi fun i => QuadraticMap.associated (R := K) Q (u' i)
      have hr := LinearMap.finrank_range_add_finrank_ker Φ
      have hrk : Module.finrank K (LinearMap.range Φ) ≤ k :=
        (Submodule.finrank_le _).trans (by simp)
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker Φ)
        (fun h => by rw [h, finrank_bot] at hr; omega)
      have hfixv : prodR Q (List.ofFn u').reverse v = v := prodR_fix Q _ v (by
        intro w hw
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hw)
        exact congr_fun (LinearMap.mem_ker.mp hv) i)
      have h3 : ψ.toLinearEquiv.toLinearMap v = v := by rw [hφ]; exact hfixv
      rw [hψ] at h3
      apply hv0
      have h2 : (2 : K) • v = 0 := by
        rw [two_smul]
        nth_rw 1 [← h3]
        exact neg_add_cancel v
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero_K
    · have hQb : ∀ i, Q (b i) ≠ 0 := by
        intro i hi
        apply b.ne_zero i
        apply hQ
        intro y
        have : QuadraticMap.associated (R := K) Q (b i) = 0 := b.ext fun j => by
          by_cases hij : i = j
          · subst hij
            simp [assoc_self, hi]
          · simp [hb i j hij]
        simp [this]
      refine ⟨fun i => (2 / Q (b i)) • QuadraticMap.associated (R := K) Q (b i),
        fun i => refl_two Q (hQb i), hQb,
        fun i v => by rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div], ?_⟩
      apply LinearEquiv.toLinearMap_injective
      rw [foldl_reflections (hf := fun i v => by
        rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div])]
      refine b.ext fun j => ?_
      rw [hψ, List.ofFn_eq_map, ← List.map_reverse,
        prodR_basis Q b hQb hb _ (List.nodup_reverse.mpr (List.nodup_finRange _)) j]
      simp

end WantedExt.LinearAlgebra.CartanDieudonneWanted
