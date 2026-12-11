/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# List decoding a random subspace using independent witnesses

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise asks for
high-probability list decoding at a rate threshold. Here a uniform fixed-dimensional subspace
ensemble is analyzed by finite counts, with exponential decay proved under a strict entropy
gap.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace Cslib.CodingTheory.RandomLinearListWitness

open Finset Module

variable (F : Type*) [Field F] [Fintype F] {n k t L e : ℕ}

/-- **Fixed-rank code ensemble.**
Over a finite field $F$, the outcomes are the actual dimension-$k$ linear subspaces of $F^n$.
Each is given the same weight when $k\le n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise refers to a
random linear code. Here randomness means uniform choice among all dimension-k subspaces, not
an unconditioned generator matrix. -/
abbrev Codes (n k : ℕ) := {C : LinearCode F (Fin n) // finrank F C = k}

private abbrev Frame (V : Type*) [AddCommGroup V] [Module F V] (t : ℕ) :=
  {f : Fin t → V // LinearIndependent F f}

omit [Fintype F] in
private lemma nonempty_codes (hk : k ≤ n) : Nonempty (Codes F n k) := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (by simpa using hk : k ≤ finrank F (Fin n → F))
  exact ⟨⟨_, (finrank_span_eq_card hv).trans (Fintype.card_fin _)⟩⟩

omit [Fintype F] in
private lemma move_frame (u v : Frame F (Fin n → F) t) :
    ∃ g : (Fin n → F) ≃ₗ[F] (Fin n → F), ∀ j, g (u.val j) = v.val j := by
  let b := Basis.span u.prop
  let c := Basis.span v.prop
  let f := b.equiv c (Equiv.refl _)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun j ↦ ?_⟩
  have h := (hg (b j)).symm
  dsimp only [f] at h
  rw [Basis.equiv_apply] at h
  simpa [b, c] using h

private noncomputable def insideEquiv (C : Codes F n k) (t : ℕ) :
    {u : Frame F (Fin n → F) t // ∀ j, u.val j ∈ C.val} ≃ Frame F C.val t where
  toFun u := ⟨fun j ↦ ⟨u.val.val j, u.prop j⟩, LinearIndependent.of_comp C.val.subtype u.val.prop⟩
  invFun v := ⟨⟨C.val.subtype ∘ v.val, v.prop.map' _ C.val.ker_subtype⟩, fun j ↦ (v.val j).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Containment probability for an independent tuple.**
Fix a finite field with $q$ elements and natural dimensions $k\le n$. For any linearly
independent sequence of $t$ words of length $n$, let $h=\max\{n-k,0\}$. At most a fraction
$q^{-ht}$ of the dimension-$k$ subspaces contain the whole sequence. The statement multiplies
through by the total number of subspaces; it also applies to the empty sequence.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise hints at adapting
a counting argument to linear codes. Here a fixed independent t-tuple is contained in at most a
q^{−(n−k)t} fraction of the uniformly chosen k-dimensional subspaces. -/
theorem frame_bound (hk : k ≤ n) (f : Fin t → Fin n → F) (hf : LinearIndependent F f) :
    Nat.card {C : Codes F n k // ∀ j, f j ∈ C.val} * Fintype.card F ^ ((n - k) * t) ≤
      Nat.card (Codes F n k) := by
  classical
  let G := Codes F n k
  let U := Frame F (Fin n → F) t
  let q := Fintype.card F
  let : Fintype G := Fintype.ofFinite _
  let : Fintype U := Fintype.ofFinite _
  let H (v : U) := #{C : G | ∀ j, v.val j ∈ C.val}
  let P (a : ℕ) := ∏ i : Fin t, (q ^ a - q ^ i.val)
  let u : U := ⟨f, hf⟩
  have goalEq : Nat.card {C : G // ∀ j, f j ∈ C.val} = H u := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [goalEq, Nat.card_eq_fintype_card]
  change H u * q ^ ((n - k) * t) ≤ Fintype.card G
  by_cases hp : H u = 0
  · simp [hp]
  obtain ⟨C, hC⟩ := card_pos.mp (Nat.pos_of_ne_zero hp)
  have hs : Submodule.span F (Set.range f) ≤ C.val := Submodule.span_le.mpr
    (by rintro _ ⟨j, rfl⟩; exact (mem_filter.mp hC).2 j)
  have htk : t ≤ k := by
    simpa [finrank_span_eq_card hf, C.prop] using Submodule.finrank_mono hs
  have hc (v : U) : H v = H u := by
    obtain ⟨g, hg⟩ := move_frame F v u
    let E : G ≃ G := (Submodule.orderIsoMapComap g).toEquiv.subtypeEquiv
      (fun D ↦ by
        change finrank F D = k ↔ finrank F (D.map g.toLinearMap) = k
        rw [g.finrank_map_eq])
    apply card_equiv E
    intro D
    simp only [mem_filter, mem_univ, true_and]
    apply forall_congr'; intro j
    change _ ↔ u.val j ∈ D.val.map g.toLinearMap
    rw [Submodule.mem_map_equiv, ← hg, g.symm_apply_apply]
  have inside (D : G) : #{v : U | ∀ j, v.val j ∈ D.val} = P k := calc
    _ = Nat.card {v : U // ∀ j, v.val j ∈ D.val} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card (Frame F D.val t) := Nat.card_congr (insideEquiv F D t)
    _ = _ := by
      rw [card_linearIndependent (show t ≤ finrank F D.val by rw [D.prop]; exact htk), D.prop]
  have cnt : H u * Fintype.card U = Fintype.card G * P k := calc
    _ = ∑ v : U, H v := by simp [hc, Nat.mul_comm]
    _ = ∑ D : G, #{v : U | ∀ j, v.val j ∈ D.val} := by simp only [H, card_filter]; rw [sum_comm]
    _ = _ := by simp [inside]
  have ambient : Fintype.card U = P n := by
    rw [← Nat.card_eq_fintype_card, card_linearIndependent (by simpa using htk.trans hk)]
    simp [P, q]
  have hprod : P k * q ^ ((n - k) * t) ≤ P n := by
    have hq : 0 < q := Fintype.card_pos
    have he : q ^ k * q ^ (n - k) = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
    have pp : q ^ ((n - k) * t) = ∏ _i : Fin t, q ^ (n - k) := by simp [pow_mul]
    dsimp only [P]
    rw [pp, ← prod_mul_distrib]
    apply prod_le_prod (s := (univ : Finset (Fin t)))
    intro i _
    have hl : 0 < q ^ (n - k) := Nat.pow_pos hq
    rw [Nat.sub_mul, he]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right _ hl) _
  have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = H u * Fintype.card U * q ^ ((n - k) * t) := by ac_rfl
    _ = _ := by rw [cnt, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (hprod.trans_eq ambient.symm)

/-- **Independent witnesses in an oversized set.**
If a finite set $S\subseteq F_q^n$ contains more than $L$ words, there are
$t=\lceil\log_q(L+1)\rceil$ linearly independent words in $S$, not merely in its span.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The rate condition uses the
base-q logarithm of L+1. Here a set of more than L words is proved to contain an independent
subset of size ⌈log_q(L+1)⌉, giving a witness for the finite count. -/
theorem rank_witness (S : Finset (Fin n → F)) (h : L < S.card) :
    let t := Nat.clog (Fintype.card F) (L + 1)
    ∃ f : Fin t → Fin n → F, LinearIndependent F f ∧ ∀ j, f j ∈ S := by
  classical
  let D := Submodule.span F (S : Set (Fin n → F))
  have hp : S.card ≤ Fintype.card F ^ finrank F D := by
    rw [← LinearCode.card_filter_mem D]
    exact card_le_card fun x hx ↦ mem_filter.mpr ⟨mem_univ _, Submodule.subset_span hx⟩
  have ht := (Nat.clog_le_iff_le_pow (Fintype.one_lt_card (α := F))).mpr (h.trans_le hp)
  obtain ⟨v, hv, _, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq F (S : Set (Fin n → F))
  exact ⟨v ∘ Fin.castLE ht, hind.comp _ (Fin.castLE_injective ht), fun j ↦ hv _⟩

/-- **Oversized Hamming list.**
For a length-$n$ linear code over a finite field, failure at integer radius $e$ and list bound
$L$ means that some center word has more than $L$ distinct codewords within distance $e$.
The center need not belong to the code.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise asks for a
list-decoding guarantee. Here its failure is recorded as the existence of a closed radius-e
ball containing more than L codewords, with no restriction that its center lie in the code. -/
@[expose] def Oversized (e L : ℕ) (C : LinearCode F (Fin n)) : Prop :=
  open scoped Classical in ∃ y, L < ((Hamming.ball y e).filter (· ∈ C)).card

/-- **Uniform fixed-rank failure probability.**
For $0\le k\le n$, the failure probability is the fraction of all dimension-$k$ codes over $F$
whose list exceeds $L$ in some radius-$e$ Hamming ball. Each code receives weight one in the
count, regardless of its number of distinct generator matrices.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The book asks for high
probability for a random linear code. Here the failure probability is defined by counting each
distinct dimension-k subspace once. -/
noncomputable def badFraction (n k e L : ℕ) : ℝ :=
  (Nat.card {C : Codes F n k // Oversized F e L C.val} : ℝ) / Nat.card (Codes F n k)

/-- **List failure bound from rank witnesses.**
Let $F$ be a finite field with $q$ elements, fix $k\le n$, and choose a $k$-dimensional
subspace of $F^n$ uniformly. For natural $e,L$, put $t=\lceil\log_q(L+1)\rceil$,
$h=\max\{n-k,0\}$, and let $V$ count words in a closed Hamming ball of radius $e$. The
probability that at least one such ball contains more than $L$ members of the chosen subspace
is at most $q^n V^t/q^{ht}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise asks about the
asymptotic rate condition. Here for t=⌈log_q(L+1)⌉ and ball volume V a union bound over centers
and rank witnesses gives finite failure probability at most q^n V^t/q^{(n−k)t}. -/
theorem badFraction_le (hk : k ≤ n) (e L : ℕ) :
    let q := Fintype.card F
    let t := Nat.clog q (L + 1)
    let V := ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j
    badFraction F n k e L ≤ ((q ^ n * V ^ t : ℕ) : ℝ) / (q ^ ((n - k) * t) : ℕ) := by
  classical
  intro q t V
  let G := Codes F n k
  let : Fintype G := Fintype.ofFinite _
  let : Nonempty G := nonempty_codes F hk
  let B := univ.filter (fun C : G ↦ Oversized F e L C.val)
  let W := q ^ ((n - k) * t)
  let E (f : Fin t → Fin n → F) := univ.filter (fun C : G ↦ ∀ j, f j ∈ C.val)
  let U (y : Fin n → F) := (Fintype.piFinset (fun _ : Fin t ↦ Hamming.ball y e)).filter
    (fun f ↦ LinearIndependent F f)
  let covers (y : Fin n → F) := (U y).biUnion E
  have hsub : B ⊆ univ.biUnion covers := by
    intro C hC
    obtain ⟨y, hy⟩ := (mem_filter.mp hC).2
    obtain ⟨f, hf, hmem⟩ := rank_witness F _ hy
    exact mem_biUnion.mpr ⟨y, mem_univ _, mem_biUnion.mpr ⟨f,
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j ↦ (mem_filter.mp (hmem j)).1), hf⟩,
      mem_filter.mpr ⟨mem_univ _, fun j ↦ (mem_filter.mp (hmem j)).2⟩⟩⟩
  have localBound (y : Fin n → F) : (covers y).card * W ≤ V ^ t * Fintype.card G := by
    have hu : (U y).card ≤ V ^ t := calc
      _ ≤ _ := card_filter_le ..
      _ = _ := by simp [Hamming.card_ball, V, q]
    have hf (f) (hh : f ∈ U y) : (E f).card * W ≤ Fintype.card G := by
      have h := frame_bound F hk f (mem_filter.mp hh).2
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card] at h
    calc
      _ ≤ (∑ f ∈ U y, (E f).card) * W := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _f ∈ U y, Fintype.card G := by rw [sum_mul]; exact sum_le_sum hf
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (Fintype.card G) hu
  have hB : B.card * W ≤ q ^ n * V ^ t * Fintype.card G := calc
    _ ≤ (∑ y, (covers y).card) * W :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _y : Fin n → F, V ^ t * Fintype.card G := by
      rw [sum_mul]; exact sum_le_sum (fun y _ ↦ localBound y)
    _ = _ := by simp [q, Nat.mul_assoc]
  have hcard : Nat.card {C : G // Oversized F e L C.val} = B.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [badFraction, hcard, Nat.card_eq_fintype_card]
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := G))
    (by exact_mod_cast (Nat.pow_pos (Fintype.card_pos (α := F)) : 0 < W))).mpr
  exact_mod_cast hB

/-- **Exponential failure bound with a strict entropy gap.**
For $n>0$, $k\le n$, and $L\ge1$, set $t=\lceil\log_q(L+1)\rceil$ over the $q$-element
field. Suppose $0\le\rho\le1-1/q$ and $e\le\rho n$. Write $H$ for the $q$-ary entropy at
$\rho$ in nats. If $t((n-k)\ln q-nH)\ge n(\ln q+\gamma)$ for $\gamma>0$, a uniformly drawn
dimension-$k$ code has list failure probability at most $\exp(-\gamma n)<1$. The strict slack
is essential for this exponential estimate; no decay at equality of the rate threshold is claimed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.10, (7.28), p. 154. The exercise asks about (7.28)
with normalized q-ary entropy. Here the stated strict gap, written using H in nats and ln q,
gives the explicit failure probability exp(−γn); no exponential decay at equality is claimed.
-/
theorem entropy_gap (hn : 0 < n) (hk : k ≤ n) {ρ γ : ℝ} (hρ : 0 ≤ ρ)
    (hmax : ρ ≤ 1 - 1 / (Fintype.card F : ℝ)) (he : (e : ℝ) ≤ ρ * n) (hγ : 0 < γ)
    (hgap : (n : ℝ) * (Real.log (Fintype.card F) + γ) ≤ Nat.clog (Fintype.card F) (L + 1) *
      (((n - k : ℕ) : ℝ) * Real.log (Fintype.card F) - n * Real.qaryEntropy (Fintype.card F) ρ)) :
    badFraction F n k e L ≤ Real.exp (-γ * n) ∧ Real.exp (-γ * n) < 1 := by
  let q := Fintype.card F
  let t := Nat.clog q (L + 1)
  let V := ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j
  have hv : (V : ℝ) ≤ Real.exp (n * Real.qaryEntropy q ρ) :=
    MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
      Fintype.one_lt_card hρ hmax he
  have hpow (a : ℕ) : (q : ℝ) ^ a = Real.exp (a * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast Fintype.card_pos (α := F))]
  refine ⟨?_, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (by positivity))⟩
  calc
    _ ≤ ((q ^ n * V ^ t : ℕ) : ℝ) / (q ^ ((n - k) * t) : ℕ) := badFraction_le F hk e L
    _ ≤ (q : ℝ) ^ n * (Real.exp (n * Real.qaryEntropy q ρ)) ^ t / (q : ℝ) ^ ((n - k) * t) := by
      push_cast; gcongr
    _ = Real.exp (n * Real.log q - t *
        (((n - k : ℕ) : ℝ) * Real.log q - n * Real.qaryEntropy q ρ)) := by
      rw [hpow n, ← Real.exp_nat_mul, hpow ((n - k) * t), ← Real.exp_add, ← Real.exp_sub]
      congr 1; push_cast; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [q, t]; linarith only [hgap])

end Cslib.CodingTheory.RandomLinearListWitness
