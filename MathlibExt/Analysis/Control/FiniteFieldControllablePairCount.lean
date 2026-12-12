/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Controllable pairs over a finite field

Partition pairs of state and input maps by their reachable subspace. For a fixed subspace, the
restriction is a controllable system and the state map is free on any chosen complement. The
Gaussian coefficient counts subspaces of each dimension. The resulting triangular identity
determines the number of systems satisfying the existing full-rank reachability criterion.
-/

namespace MathlibExt.Analysis.Control.PairCount

open Module

noncomputable section

private def generated {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] (A : Module.End K V) (B : U →ₗ[K] V) : Submodule K V :=
  Submodule.span K (Set.range fun z : ℕ × U => (A ^ z.1) (B z.2))

private abbrev Good (K V U : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] :=
  {s : Module.End K V × (U →ₗ[K] V) // generated s.1 s.2 = ⊤}

section
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

private theorem iterate_mem_generated (A : Module.End K V) (B : U →ₗ[K] V) (n : ℕ) (u : U) :
    (A ^ n) (B u) ∈ generated A B :=
  Submodule.subset_span ⟨(n, u), rfl⟩

private theorem input_mem_generated (A : Module.End K V) (B : U →ₗ[K] V) (u : U) :
    B u ∈ generated A B := by
  simpa using iterate_mem_generated A B 0 u

private theorem generated_invariant (A : Module.End K V) (B : U →ₗ[K] V) :
    generated A B ≤ (generated A B).comap A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n, u⟩, rfl⟩
  change A ((A ^ n) (B u)) ∈ generated A B
  simpa only [pow_succ', mul_apply_eq_comp] using iterate_mem_generated A B (n + 1) u

private theorem map_generated {X : Type*} [AddCommGroup X] [Module K X]
    (f : X →ₗ[K] V) (a : Module.End K X) (b : U →ₗ[K] X) (A : Module.End K V) (B : U →ₗ[K] V)
    (ha : ∀ x, f (a x) = A (f x)) (hb : ∀ u, f (b u) = B u) :
    (generated a b).map f = generated A B := by
  have h (n : ℕ) (u : U) : f ((a ^ n) (b u)) = (A ^ n) (B u) := by
    induction n with
    | zero => simpa using hb u
    | succ n ih => simp only [pow_succ', mul_apply_eq_comp, ha, ih]
  unfold generated
  rw [Submodule.map_span]
  apply congrArg (Submodule.span K)
  ext y
  constructor
  · rintro ⟨_, ⟨⟨n, u⟩, rfl⟩, rfl⟩
    exact ⟨(n, u), (h n u).symm⟩
  · rintro ⟨⟨n, u⟩, rfl⟩
    exact ⟨_, ⟨(n, u), rfl⟩, h n u⟩

private def restrictGood (W : Submodule K V) (A : Module.End K V) (B : U →ₗ[K] V)
    (hg : generated A B = W) : Good K W U := by
  let a : Module.End K W := A.restrict (fun x hx => by
    rw [← hg] at hx ⊢
    exact generated_invariant A B hx)
  let b : U →ₗ[K] W := B.codRestrict W (fun u => hg ▸ input_mem_generated A B u)
  refine ⟨(a, b), ?_⟩
  apply Submodule.map_injective_of_injective W.subtype_injective
  rw [map_generated W.subtype a b A B (fun _ => rfl) (fun _ => rfl), hg,
    Submodule.map_top, Submodule.range_subtype]

private def extendFixed {W Q : Submodule K V} (hc : IsCompl W Q)
    (g : Good K W U) (d : Q →ₗ[K] V) :
    {s : Module.End K V × (U →ₗ[K] V) // generated s.1 s.2 = W} := by
  let A : Module.End K V := LinearMap.ofIsComplProdEquiv hc (W.subtype.comp g.1.1, d)
  let B := W.subtype.comp g.1.2
  refine ⟨(A, B), ?_⟩
  have ha (w : W) : W.subtype (g.1.1 w) = A (W.subtype w) :=
    (LinearMap.ofIsCompl_apply_left hc (φ := W.subtype.comp g.1.1) (ψ := d) w).symm
  rw [← map_generated W.subtype g.1.1 g.1.2 A B ha (fun _ => rfl), g.2,
    Submodule.map_top, Submodule.range_subtype]

private def fixedSpaceEquiv {W Q : Submodule K V} (hc : IsCompl W Q) :
    {s : Module.End K V × (U →ₗ[K] V) // generated s.1 s.2 = W} ≃ Good K W U × (Q →ₗ[K] V) where
  toFun s := (restrictGood W s.1.1 s.1.2 s.2, s.1.1.domRestrict Q)
  invFun t := extendFixed hc t.1 t.2
  left_inv := by
    rintro ⟨⟨A, B⟩, hg⟩
    apply Subtype.ext
    apply Prod.ext
    · exact LinearMap.ofIsCompl_eq hc (φ := A.domRestrict W) (ψ := A.domRestrict Q) (χ := A)
        (fun _ => rfl) (fun _ => rfl)
    · exact LinearMap.ext (fun _ => rfl)
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, hg⟩, d⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · apply LinearMap.ext
        intro w
        apply Subtype.ext
        exact LinearMap.ofIsCompl_apply_left hc (φ := W.subtype.comp a) (ψ := d) w
      · exact LinearMap.ext (fun _ => Subtype.ext rfl)
    · apply LinearMap.ext
      intro q
      exact LinearMap.ofIsCompl_apply_right hc (φ := W.subtype.comp a) (ψ := d) q

end

private theorem fixed_space_count (K V U : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup U] [Module K U]
    (W : Submodule K V) :
    Nat.card {s : Module.End K V × (U →ₗ[K] V) // generated s.1 s.2 = W} =
      Nat.card (Good K W U) * Nat.card K ^
        (Module.finrank K V * (Module.finrank K V - Module.finrank K W)) := by
  obtain ⟨Q, hc⟩ := W.exists_isCompl
  have hdim := Submodule.finrank_add_eq_of_isCompl hc
  have hQ : Module.finrank K Q = Module.finrank K V - Module.finrank K W := by omega
  rw [Nat.card_congr (fixedSpaceEquiv (U := U) hc), Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := K) (V := Q →ₗ[K] V), Module.finrank_linearMap,
    hQ, Nat.mul_comm (Module.finrank K V - Module.finrank K W)]

end

section Change

variable {K V V' U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [AddCommGroup U] [Module K U]

private theorem good_card_congr (e : V ≃ₗ[K] V') :
    Nat.card (Good K V U) = Nat.card (Good K V' U) := by
  let systems : (Module.End K V × (U →ₗ[K] V)) ≃ (Module.End K V' × (U →ₗ[K] V')) :=
    e.conjRingEquiv.toEquiv.prodCongr (((LinearEquiv.refl K U).arrowCongr e).toEquiv)
  apply Nat.card_congr
  refine systems.subtypeEquiv ?_
  rintro ⟨A, B⟩
  change generated A B = ⊤ ↔ generated (e.conjRingEquiv A) (e.toLinearMap.comp B) = ⊤
  have hmap := map_generated e.toLinearMap A B (e.conjRingEquiv A) (e.toLinearMap.comp B)
    (fun x => by change e (A x) = e (A (e.symm (e x))); rw [e.symm_apply_apply]) (fun _ => rfl)
  rw [← hmap]
  simp

end Change

private theorem generated_eq_reachabilityMatrix_span {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    generated A.toLin' B.toLin' = Submodule.span K (Set.range (reachabilityMatrix A B n).col) := by
  have hstable := (discrete_reachability_and_null_controllability_of_field A B).2.2.2.2.2.2.1
  have hblock (j : ℕ) : LinearMap.range (A ^ j * B).mulVecLin ≤
      Submodule.span K (Set.range (reachabilityMatrix A B n).col) := by
    let N := max n (j + 1)
    rw [Matrix.range_mulVecLin, ← hstable N (le_max_left _ _)]
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)⟩, a), rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, u⟩, rfl⟩
    apply hblock j
    exact ⟨u, by simp only [← Matrix.toLin'_apply', Matrix.toLin'_mul_apply, Matrix.toLin'_pow]⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, a⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨((j : ℕ), Pi.single a 1), ?_⟩
    change (A.toLin' ^ (j : ℕ)) (B.toLin' (Pi.single a 1)) = (A ^ (j : ℕ) * B).col a
    rw [← Matrix.toLin'_pow, ← Matrix.toLin'_mul_apply, Matrix.toLin'_apply,
      Matrix.mulVec_single_one]

private theorem matrix_good (K : Type*) [Field K] (n m : ℕ) :
    Nat.card {s : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin m) K //
      (reachabilityMatrix s.1 s.2 n).rank = n} = Nat.card (Good K (Fin n → K) (Fin m → K)) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.prodCongr Matrix.toLin'.toEquiv Matrix.toLin'.toEquiv) ?_
  rintro ⟨A, B⟩
  change (reachabilityMatrix A B n).rank = n ↔ generated A.toLin' B.toLin' = ⊤
  rw [generated_eq_reachabilityMatrix_span, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  simpa only [Fintype.card_fin, Matrix.coe_mulVecLin] using
    (Matrix.mulVec_surjective_iff_rank_eq_card (M := reachabilityMatrix A B n)).symm

private noncomputable def count (K : Type*) [Field K] (n m : ℕ) : ℕ :=
  Nat.card (Good K (Fin n → K) (Fin m → K))

-- Partition all pairs by their reachable subspace, and then group those subspaces by dimension.
private theorem count_convolution (K : Type*) [Field K] [Finite K] (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), gaussBinom (Nat.card K) n k *
      (count K k m * Nat.card K ^ (n * (n - k))) = Nat.card K ^ (n * (n + m)) := by
  classical
  let q := Nat.card K
  let V := Fin n → K
  let U := Fin m → K
  let S := Module.End K V × (U →ₗ[K] V)
  let Sp := Submodule K V
  let F (s : S) : Sp := generated s.1 s.2
  let g (k : ℕ) := count K k m * q ^ (n * (n - k))
  let _ : Finite (Module.End K V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Finite (U →ₗ[K] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype Sp := Fintype.ofFinite Sp
  have hf (W : Sp) : Nat.card {s : S // F s = W} = g (finrank K W) := by
    change Nat.card {s : S // generated s.1 s.2 = W} = _
    have hcongr : Nat.card (Good K W U) = count K (finrank K W) m :=
      good_card_congr (U := U) (Module.finBasis K W).equivFun
    rw [fixed_space_count, hcongr, Module.finrank_fin_fun]
  have hsum : Nat.card S = ∑ W : Sp, g (finrank K W) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F), Nat.card_sigma]
    exact Finset.sum_congr rfl fun W _ => hf W
  let dim (W : Sp) : Fin (n + 1) := ⟨finrank K W, by
    have hh := W.finrank_le
    rw [show finrank K V = n from Module.finrank_fin_fun K] at hh
    omega⟩
  have hd (i : Fin (n + 1)) : Nat.card {W : Sp // dim W = i} = gaussBinom q n i := by
    have eqv : {W : Sp // dim W = i} ≃ {W : Sp // finrank K W = i.val} :=
      Equiv.subtypeEquivRight fun _ => Fin.ext_iff
    rw [Nat.card_congr eqv, Submodule.card_submodule_finrank_eq_gaussBinom]
    simp [V, q]
  have regroup : (∑ W : Sp, g (finrank K W)) = ∑ i : Fin (n + 1),
      gaussBinom q n i * g i := by
    let e := Equiv.sigmaFiberEquiv dim
    let _ (i : Fin (n + 1)) : Fintype {W : Sp // dim W = i} := Fintype.ofFinite _
    rw [← e.sum_comp (fun W => g (finrank K W)), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ y : {W : Sp // dim W = i}, g (finrank K y.val)) = _
    have eqg (w : {W : Sp // dim W = i}) : g (finrank K w.val) = g i.val :=
      congrArg g (congrArg Fin.val w.property)
    rw [Finset.sum_const_nat (m := g i.val) (fun w _ => eqg w),
      Finset.card_univ, Fintype.card_eq_nat_card, hd]
  have total : Nat.card S = q ^ (n * (n + m)) := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := Module.End K V),
      Module.natCard_eq_pow_finrank (K := K) (V := U →ₗ[K] V), Module.finrank_linearMap,
      Module.finrank_linearMap, ← pow_add]
    change _ ^ _ = Nat.card K ^ _
    congr 1
    simp only [V, U, Module.finrank_fin_fun]
    ring
  have h := (hsum.trans regroup).symm.trans total
  rw [← Fin.sum_univ_eq_sum_range (fun k => gaussBinom (Nat.card K) n k *
    (count K k m * Nat.card K ^ (n * (n - k))))]
  exact h

private theorem triangular_unique (q : ℕ) (f g : ℕ → ℕ)
    (h : ∀ n, ∑ k ∈ Finset.range (n + 1), gaussBinom q n k * (f k * q ^ (n * (n - k))) =
      ∑ k ∈ Finset.range (n + 1), gaussBinom q n k * (g k * q ^ (n * (n - k)))) (n : ℕ) :
    f n = g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have prev : (∑ k ∈ Finset.range n, gaussBinom q n k * (f k * q ^ (n * (n - k)))) =
        ∑ k ∈ Finset.range n, gaussBinom q n k * (g k * q ^ (n * (n - k))) :=
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
    have hh := h n
    simp only [Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, mul_one,
      gaussBinom_self, one_mul, prev, Nat.add_right_inj] at hh
    exact hh

private def ans (q m n : ℕ) : ℕ :=
  q ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.range n, (q ^ (m + i) - 1)

private theorem ans_succ (q m k : ℕ) :
    ans q m (k + 1) = q ^ (k + 1) * (q ^ (m + k) - 1) * ans q m k := by
  have ht : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring]
    omega
  simp only [ans, ht, pow_add, Finset.prod_range_succ]
  ac_rfl

-- The reverse Pascal rule follows from the defining Pascal rule by induction.
private theorem gauss_pascal (q n k : ℕ) (hk : k ≤ n) :
    gaussBinom q (n + 1) (k + 1) =
      gaussBinom q n (k + 1) + q ^ (n - k) * gaussBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    by_cases h : k = n + 1
    · subst k
      simp [gaussBinom_eq_zero_of_lt q (n + 1) (n + 1 + 1) (by omega)]
    have hk' : k ≤ n := by omega
    cases k with
    | zero =>
      conv_lhs => rw [gaussBinom_succ_succ, ih 0 (by omega)]
      rw [gaussBinom_succ_succ]
      simp [pow_succ]
      ring
    | succ k =>
      conv_lhs => rw [gaussBinom_succ_succ, ih k (by omega), ih (k + 1) hk']
      simp only [gaussBinom_succ_succ, Nat.succ_sub_succ_eq_sub]
      rw [show n - k = n - (k + 1) + 1 by omega, pow_succ q (n - (k + 1)), pow_succ q (k + 1)]
      ring

-- Transpose the reverse Pascal rule against an arbitrary weight.
private theorem gauss_sum_succ (q n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (n + 1 + 1), gaussBinom q (n + 1) k * f k =
      ∑ k ∈ Finset.range (n + 1), gaussBinom q n k * (f k + q ^ (n - k) * f (k + 1)) := by
  have hs : (∑ k ∈ Finset.range (n + 1), gaussBinom q n (k + 1) * f (k + 1)) + f 0 =
      ∑ k ∈ Finset.range (n + 1), gaussBinom q n k * f k := by
    have e := Finset.sum_range_succ' (fun k => gaussBinom q n k * f k) (n + 1)
    rw [Finset.sum_range_succ] at e
    simpa [gaussBinom_eq_zero_of_lt q n (n + 1) (by omega)] using e.symm
  have hp : (∑ k ∈ Finset.range (n + 1), gaussBinom q (n + 1) (k + 1) * f (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), (gaussBinom q n (k + 1) * f (k + 1) +
        gaussBinom q n k * (q ^ (n - k) * f (k + 1))) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [gauss_pascal q n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    ring
  rw [Finset.sum_range_succ', hp, Finset.sum_add_distrib]
  simp only [gaussBinom_zero_right, one_mul, mul_add, Finset.sum_add_distrib]
  rw [add_right_comm, hs]

private def weight (q m n k : ℕ) : ℕ := ans q m k * q ^ (n * (n - k))

private theorem weight_step (q m n k : ℕ) (hq : 1 < q) (hk : k ≤ n) :
    weight q m (n + 1) k + q ^ (n - k) * weight q m (n + 1) (k + 1) =
      q ^ (2 * n + 1 + m) * weight q m n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h₀ : k + d - k = d := by omega
  have h₁ : k + d + 1 - k = d + 1 := by omega
  have h₂ : k + d + 1 - (k + 1) = d := by omega
  let e := (k + d + 1) * (d + 1)
  have hp : q ^ d * q ^ (k + 1) * q ^ ((k + d + 1) * d) = q ^ e := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp [e]; ring
  have ht : q ^ e * q ^ (m + k) = q ^ (2 * (k + d) + 1 + m) * q ^ ((k + d) * d) := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp [e]; ring
  have hpos : 0 < q ^ (m + k) := Nat.pow_pos (by omega)
  simp only [weight, ans_succ, h₀, h₁, h₂]
  calc
    _ = ans q m k * (q ^ e + (q ^ d * q ^ (k + 1) * q ^ ((k + d + 1) * d)) *
        (q ^ (m + k) - 1)) := by dsimp [e]; ring
    _ = ans q m k * (q ^ e * (1 + (q ^ (m + k) - 1))) := by rw [hp]; ring
    _ = _ := by rw [show 1 + (q ^ (m + k) - 1) = q ^ (m + k) by omega, ht]; ac_rfl

private theorem ans_convolution (q m n : ℕ) (hq : 1 < q) :
    ∑ k ∈ Finset.range (n + 1), gaussBinom q n k * (ans q m k * q ^ (n * (n - k))) =
      q ^ (n * (n + m)) := by
  change ∑ k ∈ Finset.range (n + 1), gaussBinom q n k * weight q m n k = _
  induction n with
  | zero => simp [weight, ans]
  | succ n ih =>
    rw [gauss_sum_succ]
    calc
      _ = ∑ k ∈ Finset.range (n + 1), q ^ (2 * n + 1 + m) *
          (gaussBinom q n k * weight q m n k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [weight_step q m n k hq (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
        ac_rfl
      _ = _ := by rw [← Finset.mul_sum, ih, ← pow_add]; congr 1; ring

end MathlibExt.Analysis.Control.PairCount

namespace MathlibExt.Analysis.Control

open PairCount

/-- **Counting controllable matrix pairs over a finite field.** Let $K$ be a field with $q$
elements, and let $n,m$ be natural numbers. The number of ordered pairs consisting of an
$n\times n$ state matrix $A$ and an $n\times m$ input matrix $B$ for which the reachability
matrix $[B,AB,\ldots,A^{n-1}B]$ has rank $n$ is
$q^{n(n+1)/2}\prod_{i=0}^{n-1}(q^{m+i}-1)$. At $n=0$ the empty product gives one pair;
for $n>0$ and $m=0$ there are none.

Source: J. Lieb, *The Probability of Primeness for Specially Structured Polynomial Matrices
over Finite Fields with Applications to Linear Systems and Convolutional Codes*, Mathematics of
Control, Signals, and Systems 29 (2017), Article 8,
[DOI](https://doi.org/10.1007/s00498-017-0191-z), read in
[arXiv:1609.02310v2](https://arxiv.org/pdf/1609.02310v2), §3, Theorem 3.1, (6), p. 14.
Lieb states the reachability probability and attributes it to Helmke, Jordan and Lieb,
reference [6], Theorem 1 (not read). The unnormalized count and the cases of zero state or
input dimension are derived here. -/
public theorem natCard_controllable_pairs (K : Type*) [Field K] [Finite K] (n m : ℕ) :
    Nat.card {s : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin m) K //
      (reachabilityMatrix s.1 s.2 n).rank = n} =
        Nat.card K ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.range n, (Nat.card K ^ (m + i) - 1) := by
  rw [matrix_good]
  exact triangular_unique (Nat.card K) (fun k => count K k m) (ans (Nat.card K) m)
    (fun k => (count_convolution K k m).trans (ans_convolution _ _ _ Finite.one_lt_card).symm) n

end MathlibExt.Analysis.Control
