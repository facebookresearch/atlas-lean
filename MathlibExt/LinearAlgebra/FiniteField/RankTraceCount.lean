/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Counting square matrices by rank and trace

For a nonzero subspace `W`, maps landing in `W` occur equally often at each trace:
translation by a suitable rank-one map changes the trace by any given scalar. For the zero
subspace, only the zero map occurs. Inverting these counts on the finite lattice of subspaces
and then grouping images by dimension gives the signed difference for each rank.
-/

namespace Matrix.RankTraceCount

open scoped Classical in
private theorem bounded_diff (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W : Submodule K V) (t : K) (ht : t ≠ 0) :
    (Nat.card {f : Module.End K V // f.range ≤ W ∧ LinearMap.trace K V f = 0} : ℤ) -
      (Nat.card {f : Module.End K V // f.range ≤ W ∧ LinearMap.trace K V f = t} : ℤ) =
        if W = ⊥ then 1 else 0 := by
  classical
  let Fiber (s : K) := {f : Module.End K V // f.range ≤ W ∧ LinearMap.trace K V f = s}
  change (Nat.card (Fiber 0) : ℤ) - Nat.card (Fiber t) = _
  by_cases hW : W = ⊥
  · have hz {f : Module.End K V} (hf : f.range ≤ W) : f = 0 :=
      LinearMap.range_eq_bot.mp (le_bot_iff.mp (hW ▸ hf))
    have h0 : Nat.card (Fiber 0) = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      exact ⟨⟨0, by simp, map_zero _⟩, fun f ↦ Subtype.ext (hz f.property.1)⟩
    have : IsEmpty (Fiber t) := ⟨fun f ↦ by
      have hf := f.property.2
      rw [hz f.property.1, map_zero] at hf
      exact ht hf.symm⟩
    simp [hW, h0]
  · obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.mp hW
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv0
    let u : Module.End K V := t • φ.smulRight v
    have hu (x : V) : u x ∈ W := W.smul_mem _ (W.smul_mem _ hv)
    have htr : LinearMap.trace K V u = t := by simp [u, hφ]
    let e : Fiber 0 ≃ Fiber t :=
      { toFun := fun f ↦ ⟨f.val + u, by
          rintro _ ⟨x, rfl⟩
          exact W.add_mem (f.property.1 ⟨x, rfl⟩) (hu x), by
          rw [map_add, f.property.2, htr, zero_add]⟩
        invFun := fun f ↦ ⟨f.val - u, by
          rintro _ ⟨x, rfl⟩
          exact W.sub_mem (f.property.1 ⟨x, rfl⟩) (hu x), by
          rw [map_sub, f.property.2, htr, sub_self]⟩
        left_inv := fun f ↦ Subtype.ext (add_sub_cancel_right f.val u)
        right_inv := fun f ↦ Subtype.ext (sub_add_cancel f.val u) }
    simp [Nat.card_congr e, hW]

open Classical in
private theorem sum_exact_card_le {P X : Type*} [PartialOrder P] [Fintype P] [Finite X]
    (f : X → P) (p : P) :
    (∑ q ∈ Finset.univ.filter (· ≤ p), (Nat.card {x // f x = q} : ℤ)) =
      (Nat.card {x // f x ≤ p} : ℤ) := by
  classical
  let := Fintype.ofFinite X
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.cast_sum]
  apply congrArg (Nat.cast : ℕ → ℤ)
  simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.univ.filter (· ≤ p)) f

open Classical in
/-- On a finite poset, signed counts on principal lower sets determine signed fiber counts. -/
private theorem exact_diff_of_cumulative {P X Y : Type*} [PartialOrder P] [Fintype P]
    [Finite X] [Finite Y] (f : X → P) (g : Y → P) (w : P → ℤ)
    (h : ∀ p, (Nat.card {x // f x ≤ p} : ℤ) - (Nat.card {y // g y ≤ p} : ℤ) =
      ∑ z : P, if z ≤ p then w z else 0) (p : P) :
    (Nat.card {x // f x = p} : ℤ) - (Nat.card {y // g y = p} : ℤ) = w p := by
  classical
  let d (q : P) := (Nat.card {x // f x = q} : ℤ) - (Nat.card {y // g y = q} : ℤ)
  change d p = w p
  induction p using (wellFounded_lt : WellFounded ((· < ·) : P → P → Prop)).induction with
  | h p ih =>
    let s := Finset.univ.filter (· ≤ p)
    have total : ∑ q ∈ s, d q = ∑ q ∈ s, w q := by
      dsimp only [s, d]
      rw [Finset.sum_sub_distrib, sum_exact_card_le, sum_exact_card_le, Finset.sum_filter]
      exact h p
    have strict : ∑ q ∈ s.erase p, d q = ∑ q ∈ s.erase p, w q := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      exact ih q (lt_of_le_of_ne (Finset.mem_filter.mp hmem).2 hne)
    have hp : p ∈ s := by simp [s]
    rw [← Finset.add_sum_erase s d hp, ← Finset.add_sum_erase s w hp, strict] at total
    exact add_right_cancel total

private def weight (q k : ℕ) : ℤ := (-1 : ℤ) ^ k * (q : ℤ) ^ k.choose 2

private theorem weight_succ (q k : ℕ) :
    weight q (k + 1) = -(q : ℤ) ^ k * weight q k := by
  rw [weight, weight, pow_succ (-1 : ℤ), Nat.choose_succ_succ' k 1, Nat.choose_one_right,
    pow_add]
  ring

private theorem gauss_weight_sum (q n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (MathlibExt.gaussBinom q n k : ℤ) * weight q k) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [weight]
  | succ n =>
    -- In each partial sum the only uncancelled term is its upper boundary.
    have partialSum (t : ℕ) :
        (∑ k ∈ Finset.range (t + 1), (MathlibExt.gaussBinom q (n + 1) k : ℤ) * weight q k) =
          (q : ℤ) ^ t * (MathlibExt.gaussBinom q n t : ℤ) * weight q t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih, MathlibExt.gaussBinom_succ_succ, weight_succ]
        ring
    rw [partialSum, MathlibExt.gaussBinom_eq_zero_of_lt (q : ℤ) n (n + 1) (Nat.lt_succ_self n)]
    simp

private theorem cast_gauss (q n j : ℕ) :
    ((MathlibExt.gaussBinom q n j : ℕ) : ℤ) = MathlibExt.gaussBinom (q : ℤ) n j := by
  induction n generalizing j <;> cases j <;> simp_all [MathlibExt.gaussBinom_succ_succ]

open scoped Classical in
private theorem sum_subspaces_le (K V : Type*) [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype (Submodule K V)]
    (W : Submodule K V) (w : ℕ → ℤ) :
    (∑ S : Submodule K V, if S ≤ W then w (Module.finrank K S) else 0) =
      ∑ k ∈ Finset.range (Module.finrank K W + 1),
        (MathlibExt.gaussBinom (Nat.card K) (Module.finrank K W) k : ℤ) * w k := by
  classical
  let : Fintype (Set.Iic W) := Fintype.ofFinite _
  let : Fintype (Submodule K W) := Fintype.ofEquiv _ W.mapIic.toEquiv.symm
  let d (T : Submodule K W) := Module.finrank K T
  have hdim (T : Submodule K W) : d T = Module.finrank K (W.mapIic T).1 :=
    (Submodule.equivMapOfInjective W.subtype W.subtype_injective T).finrank_eq
  have hmem (T : Submodule K W) : d T ∈ Finset.range (Module.finrank K W + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le T.finrank_le)
  calc
    _ = ∑ S : Set.Iic W, w (Module.finrank K S.1) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = ∑ T : Submodule K W, w (d T) := by
      simp_rw [hdim]
      exact (W.mapIic.toEquiv.sum_comp (fun S : Set.Iic W ↦ w (Module.finrank K S.1))).symm
    _ = ∑ k ∈ Finset.range (Module.finrank K W + 1),
          ∑ _T ∈ Finset.univ.filter (fun T ↦ d T = k), w k :=
      (Finset.sum_fiberwise_of_maps_to' (fun T _ ↦ hmem T) w).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have hc := Submodule.card_submodule_finrank_eq_gaussBinom K W k
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
      rw [Finset.sum_const, nsmul_eq_mul, hc, cast_gauss]

open Module

private noncomputable abbrev N (K : Type*) [Field K] (n r : ℕ) (t : K) :=
  Nat.card {A : Matrix (Fin n) (Fin n) K // A.rank = r ∧ A.trace = t}

/-- In coordinates on `W`, a map with image `W` is a matrix with independent rows. -/
private noncomputable def rangeFrames {K : Type*} [Field K] {n m r : ℕ}
    (W : Submodule K (Fin n → K)) (hW : finrank K W = r) :
    {f : (Fin m → K) →ₗ[K] (Fin n → K) // f.range = W} ≃
      {v : Fin r → Fin m → K // LinearIndependent K v} := by
  classical
  let b := finBasisOfFinrankEq K W hW
  let d := Pi.basisFun K (Fin m)
  let restrict : {f : (Fin m → K) →ₗ[K] (Fin n → K) // f.range = W} ≃
      {g : (Fin m → K) →ₗ[K] W // g.range = ⊤} := {
    toFun f := ⟨f.1.codRestrict W (fun x ↦ f.2.le (f.1.mem_range_self x)), by
      simp [LinearMap.range_codRestrict, f.2]⟩
    invFun g := ⟨W.subtype.comp g.1, by simp [LinearMap.range_comp, g.2]⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  refine restrict.trans (((toLin d b).toEquiv.subtypeEquiv (p := fun A ↦ LinearIndependent K A.row)
    (q := fun g ↦ g.range = ⊤) ?_).symm)
  intro A
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← A.rank_eq_finrank_span_row,
    Fintype.card_fin, A.rank_eq_finrank_range_toLin b d, Submodule.eq_top_iff_finrank_eq, hW]
  exact eq_comm

private theorem rect_card (K : Type*) [Field K] [Finite K] (n m r : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin m) K // A.rank = r} =
      MathlibExt.gaussBinom (Nat.card K) n r *
        ∏ i ∈ Finset.range r, (Nat.card K ^ m - Nat.card K ^ i) := by
  classical
  let _ := Fintype.ofFinite K
  by_cases hr : r ≤ m
  · let maps := (toLin' (R := K) (m := Fin n) (n := Fin m)).toEquiv.subtypeEquiv
      (p := fun A ↦ A.rank = r) (q := fun f ↦ finrank K f.range = r) (fun _ ↦ Iff.rfl)
    let images := Equiv.sigmaSubtypeFiberEquivSubtype
      (fun f : (Fin m → K) →ₗ[K] (Fin n → K) ↦ f.range)
      (q := fun W ↦ finrank K W = r) (p := fun f ↦ finrank K f.range = r) (fun _ ↦ Iff.rfl)
    rw [Nat.card_congr ((maps.trans images.symm).trans
      (Equiv.sigmaEquivProdOfEquiv fun W ↦ rangeFrames W.1 W.2)), Nat.card_prod,
      Submodule.card_submodule_finrank_eq_gaussBinom,
      card_linearIndependent (K := K) (V := Fin m → K) (by simpa using hr)]
    simp only [finrank_fin_fun, Nat.card_eq_fintype_card, ← Fin.prod_univ_eq_prod_range]
  · have : IsEmpty {A : Matrix (Fin n) (Fin m) K // A.rank = r} :=
      ⟨fun A ↦ hr (A.2 ▸ A.1.rank_le_width)⟩
    rw [Nat.card_of_isEmpty, Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge hr))
      (Nat.sub_self (Nat.card K ^ m)), mul_zero]

open scoped Classical in
private theorem absolute_count (K : Type*) [Field K] [Finite K] (n r : ℕ) (D : ℤ)
    (hD : ∀ t : K, t ≠ 0 → (N K n r 0 : ℤ) - N K n r t = D) (t : K) :
    (Nat.card K : ℤ) * N K n r t =
      ((MathlibExt.gaussBinom (Nat.card K) n r *
        ∏ i ∈ Finset.range r, (Nat.card K ^ n - Nat.card K ^ i) : ℕ) : ℤ) +
      if t = 0 then ((Nat.card K : ℤ) - 1) * D else -D := by
  classical
  let _ := Fintype.ofFinite K
  -- Forgetting the trace tag is a bijection onto the matrices of rank `r`.
  let fibers : (Σ s : K, {A : Matrix (Fin n) (Fin n) K // A.rank = r ∧ A.trace = s}) ≃
      {A : Matrix (Fin n) (Fin n) K // A.rank = r} := {
    toFun x := ⟨x.2.1, x.2.2.1⟩
    invFun A := ⟨A.1.trace, A.1, A.2, rfl⟩
    left_inv := fun ⟨_, _, _, rfl⟩ ↦ rfl
    right_inv := fun _ ↦ rfl }
  have total : Nat.card {A : Matrix (Fin n) (Fin n) K // A.rank = r} = ∑ s : K, N K n r s :=
    (Nat.card_congr fibers).symm.trans Nat.card_sigma
  -- Every trace contributes the same baseline; zero contributes `D` extra.
  let E : ℤ := (N K n r 0 : ℤ) - D
  have count (s : K) : (N K n r s : ℤ) = E + (if s = 0 then D else 0) := by
    by_cases hs : s = 0
    · simp [hs, E]
    · simp only [hs, ite_false, add_zero, E]
      have := hD s hs
      omega
  rw [← rect_card K n n r, total, Nat.cast_sum]
  simp_rw [count]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Fintype.sum_ite_eq']
  split_ifs <;> ring

open Module

private theorem matrix_diff (K : Type*) [Field K] [Finite K] (n r : ℕ) (t : K) (ht : t ≠ 0) :
    (N K n r 0 : ℤ) - N K n r t =
      weight (Nat.card K) r * (MathlibExt.gaussBinom (Nat.card K) n r : ℤ) := by
  classical
  let V := Fin n → K
  let q := Nat.card K
  let T (s : K) := {f : End K V // LinearMap.trace K V f = s}
  let image (s : K) (f : T s) := f.val.range
  have : Finite (End K V) := Module.finite_of_finite K
  have : Finite (Submodule K V) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule K V)
  let w (S : Submodule K V) := weight q (finrank K S)
  have lower (W : Submodule K V) (s : K) : Nat.card {f : T s // image s f ≤ W} =
      Nat.card {f : End K V // f.range ≤ W ∧ LinearMap.trace K V f = s} := by
    apply Nat.card_congr
    exact (Equiv.subtypeSubtypeEquivSubtypeInter (fun f : End K V => LinearMap.trace K V f = s)
      (fun f => f.range ≤ W)).trans (Equiv.subtypeEquivRight fun _ => and_comm)
  have partialSums (W : Submodule K V) :
      (Nat.card {f : T 0 // image 0 f ≤ W} : ℤ) - Nat.card {f : T t // image t f ≤ W} =
        ∑ S : Submodule K V, if S ≤ W then w S else 0 := by
    rw [lower W 0, lower W t, bounded_diff K V W t ht, sum_subspaces_le K V W (weight q)]
    rw [gauss_weight_sum]
    simp only [Submodule.finrank_eq_zero]
  have exactSums := exact_diff_of_cumulative (image 0) (image t) w partialSums
  let S := {W : Submodule K V // finrank K W = r}
  let _ := Fintype.ofFinite S
  have stratify (s : K) : N K n r s = ∑ W : S, Nat.card {f : T s // image s f = W.val} := by
    let e : {A : Matrix (Fin n) (Fin n) K // A.rank = r ∧ A.trace = s} ≃
        {f : T s // finrank K (image s f) = r} := by
      refine ((Matrix.toLin'.toEquiv.subtypeEquiv
        (q := fun f : End K V => LinearMap.trace K V f = s ∧ finrank K f.range = r) ?_).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun f : End K V => LinearMap.trace K V f = s)
          (fun f => finrank K f.range = r)).symm)
      intro A
      change (A.rank = r ∧ A.trace = s) ↔ LinearMap.trace K _ A.toLin' = s ∧ A.rank = r
      rw [Matrix.trace_toLin'_eq, and_comm]
    refine (Nat.card_congr e).trans ?_
    rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype (image s)
      (p := fun f => finrank K (image s f) = r) (q := fun W => finrank K W = r)
      (fun _ => Iff.rfl)), Nat.card_sigma]
  have hS : Nat.card S = MathlibExt.gaussBinom q n r := by
    simpa only [S, V, finrank_fin_fun] using Submodule.card_submodule_finrank_eq_gaussBinom K V r
  rw [stratify 0, stratify t, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ _W : S, weight q r := Finset.sum_congr rfl fun W _ => by
      simpa only [w, W.prop] using exactSums W.val
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, hS, nsmul_eq_mul,
      cast_gauss, mul_comm]

end Matrix.RankTraceCount

namespace Matrix

open RankTraceCount

open scoped Classical in
/-- **Matrices of prescribed rank and trace over a finite field.** Over a field of order $q$,
let $N_r(t)$ count the $n\times n$ matrices of rank $r$ with trace $t$, and put

$$D=(-1)^r q^{\binom r2}\binom{n}{r}_q,\qquad
T=\binom nr_q\prod_{i=0}^{r-1}(q^n-q^i).$$

All nonzero traces have the same count, and $N_r(0)-N_r(t)=D$ for each $t\ne0$. In particular
$qN_r(0)=T+(q-1)D$ and $qN_r(t)=T-D$ for $t\ne0$. The counts include the empty matrix
and vanish for $r>n$.

Source: M. Gadouleau and Z. Yan, *MacWilliams Identity for Codes with the Rank Metric*,
EURASIP Journal on Wireless Communications and Networking 2008, Article 754021,
[DOI](https://doi.org/10.1155/2008/754021), read in
[arXiv:0706.1751v3](https://arxiv.org/pdf/0706.1751v3), §II-C, p. 4, and §III-C,
Corollary 1, (19)–(20), p. 9. They give the rank-class size (citing Gabidulin [10]) and the
rank-metric transform coefficients. For $n\ge1$ and $0\le r\le n$, (20) at $i=m=n,\ j=r$
gives $D$. The ordinary matrix trace counts are proved here, also for $n=0$ and $r>n$. -/
public theorem natCard_rank_trace (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    let q := Nat.card K
    let N (t : K) := Nat.card {A : Matrix (Fin n) (Fin n) K // A.rank = r ∧ A.trace = t}
    let D := (-1 : ℤ) ^ r * (q : ℤ) ^ r.choose 2 * (MathlibExt.gaussBinom q n r : ℤ)
    let T := MathlibExt.gaussBinom q n r * ∏ i ∈ Finset.range r, (q ^ n - q ^ i)
    (∀ s t : K, s ≠ 0 → t ≠ 0 → N s = N t) ∧
      (∀ t : K, t ≠ 0 → (N 0 : ℤ) - N t = D) ∧
      ∀ t : K, (q : ℤ) * N t = T + (if t = 0 then ((q : ℤ) - 1) * D else -D) := by
  classical
  have h := matrix_diff K n r
  refine ⟨?_, h, absolute_count K n r _ h⟩
  intro s t hs ht
  have h₁ := h s hs
  have h₂ := h t ht
  change N K n r s = N K n r t
  omega

end Matrix
