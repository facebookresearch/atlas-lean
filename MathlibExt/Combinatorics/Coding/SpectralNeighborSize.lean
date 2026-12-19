/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

/-!
# Vertex neighborhoods from an adjacency spectral bound

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.10(1)–(2), p. 229 asks about $S\cup N(S)$ and an
additive Ramanujan expansion loss. Here the open neighbourhood is bounded; the additive and
multiplicative losses are proved at different explicit density cutoffs.
-/

public section

namespace MathlibExt.Combinatorics.SpectralNeighbor

open Finset Matrix SpectralExpander EndpointMapMultigraph Real

/-- **Open vertex neighborhood.**
For a finite simple graph $G$ and vertex set $S$, collect the vertices adjacent to at least
one member of $S$. Members of $S$ are not added automatically, nor are they excluded if they
have a neighbor in $S$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.10(1) and footnote 9, p. 229. -/
@[expose] def neighbors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Finset V := S.biUnion (fun v ↦ G.neighborFinset v)

private lemma sum_shift_sq {V : Type*} [Fintype V] (f : V → ℝ) (c : ℝ) :
    ∑ v, (f v - c) ^ 2 = ∑ v, (f v) ^ 2 - 2 * c * (∑ v, f v) + Fintype.card V * c ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum]; ring

private lemma sum_ind {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ v, indicator S v = S.card := by simp [indicator]

private lemma sum_mulVec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hr : G.IsRegularOfDegree d) (x : V → ℝ) :
    ∑ v, (G.adjMatrix ℝ *ᵥ x) v = d * ∑ v, x v := by
  have hrow : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    funext v
    simpa using G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hr (v := v)
  rw [← one_dotProduct, dotProduct_mulVec, ← mulVec_transpose, G.transpose_adjMatrix, hrow,
    smul_dotProduct, one_dotProduct, smul_eq_mul]

/-- **First and second moments of neighbor counts.**
In a finite $d$-regular simple graph let $A$ be its real adjacency matrix. Assume that on
zero-sum vectors its Euclidean norm bound is $\lambda$ (unnormalized). For nonempty $S$ of
density $\alpha$ the vector $f=A1_S$ counts adjacent members of $S$. Its sum is $d|S|$ and
its sum of squares is at most $|S|[\alpha d^2+(1-\alpha)\lambda^2]$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.10(1), p. 229 asks for expansion after adjoining
$S$. Here first and second moments of the neighbour-count vector are established as an
alternative route to an open-neighbourhood bound. -/
theorem neighbor_moments {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hr : G.IsRegularOfDegree d) {L : ℝ}
    (hL : IsSpectralBound (G.adjMatrix ℝ) L) (S : Finset V) (hS : S.Nonempty) :
    let a := (S.card : ℝ) / Fintype.card V
    let f := G.adjMatrix ℝ *ᵥ indicator S
    (∑ v, f v) = d * S.card ∧ (∑ v, (f v) ^ 2) ≤ S.card * (a * d ^ 2 + (1 - a) * L ^ 2) := by
  intro a f
  have nn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (hS.card_pos.trans_le S.card_le_univ)
  have ha : (Fintype.card V : ℝ) * a = S.card := by dsimp [a]; field_simp
  have hf : ∑ v, f v = d * (S.card : ℝ) := (sum_mulVec G hr _).trans (by rw [sum_ind])
  refine ⟨hf, ?_⟩
  let x : V → ℝ := fun v ↦ indicator S v - a
  have hx : ∑ v, x v = 0 := by simp only [x, sum_sub_distrib, sum_ind, sum_const, card_univ,
    nsmul_eq_mul, ha, sub_self]
  have him (v : V) : (G.adjMatrix ℝ *ᵥ x) v = f v - d * a := by
    change (G.adjMatrix ℝ *ᵥ (indicator S - Function.const V a)) v = _
    rw [mulVec_sub, Pi.sub_apply, G.adjMatrix_mulVec_const_apply_of_regular hr]
  have hsp := hL x hx
  simp only [dotProduct, ← sq, him, x] at hsp
  rw [sum_shift_sq, sum_shift_sq, hf, sum_ind] at hsp
  have hid : ∑ v, (indicator S v) ^ 2 = S.card := by
    convert sum_ind S using 1; apply sum_congr rfl; intro v _
    by_cases h : v ∈ S <;> simp [indicator, h]
  rw [hid] at hsp
  have e₁ : (Fintype.card V : ℝ) * (d * a) ^ 2 = (S.card : ℝ) * a * d ^ 2 := by
    linear_combination (a * d ^ 2) * ha
  have e₂ : (Fintype.card V : ℝ) * a ^ 2 = (S.card : ℝ) * a := by linear_combination a * ha
  rw [e₁, e₂] at hsp; linarith only [hsp]

/-- **Spectral lower bound for the open neighborhood.**
Let $G$ be a finite simple $d$-regular graph with $d>0$, with unnormalized adjacency norm
at most $\lambda$ on real zero-sum vectors. For a nonempty set $S$ of density $\alpha$,
the expansion ratio $|N(S)|/|S|$ is at least $d^2/(\alpha d^2+(1-\alpha)\lambda^2)$.
This bounds the open neighborhood itself, even if it is disjoint from $S$.

Sources: R. M. Tanner (1984), via D. A. Spielman, *Spectral Graph Theory*, Lecture 10
"Properties of Expanders" (October 2, 2009), §10.3, Theorem 10.3.1, p. 10-4, for the
open-neighborhood bound, with $\epsilon=\lambda/d$ (not read; unverified).
V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.10(1), p. 229, for the same bound stated for $|N(S)\cup S|$. -/
theorem open_ratio {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) {L : ℝ}
    (hL : IsSpectralBound (G.adjMatrix ℝ) L) (S : Finset V) (hS : S.Nonempty) :
    let a := (S.card : ℝ) / Fintype.card V
    (d : ℝ) ^ 2 / (a * d ^ 2 + (1 - a) * L ^ 2) ≤ (neighbors G S).card / (S.card : ℝ) := by
  intro a
  let f := G.adjMatrix ℝ *ᵥ indicator S
  let T := neighbors G S
  have hzero (v) (hv : v ∉ T) : f v = 0 := by
    rw [show f v = _ from G.adjMatrix_mulVec_apply v (indicator S)]
    apply sum_eq_zero; intro u hu
    have hn : u ∉ S := fun hs ↦ hv (mem_biUnion.mpr
      ⟨u, hs, (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm⟩)
    simp [indicator, hn]
  have hm := neighbor_moments G hr hL S hS
  change (∑ v, f v) = d * (S.card : ℝ) ∧
    (∑ v, (f v) ^ 2) ≤ S.card * (a * d ^ 2 + (1 - a) * L ^ 2) at hm
  have sumT := sum_subset (f := f) (subset_univ T) (fun v _ h ↦ hzero v h)
  have sqT := sum_subset (f := fun v ↦ (f v) ^ 2) (subset_univ T) (fun v _ h ↦ by simp [hzero v h])
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sumT, sqT, hm.1] at hcs
  have H := hcs.trans (mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg T.card))
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (hS.card_pos.trans_le S.card_le_univ)
  have ha : a ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast S.card_le_univ)
  have hap : 0 < a := div_pos hs hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have den := add_pos_of_pos_of_nonneg (mul_pos hap (sq_pos_of_pos hd'))
    (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg L))
  rw [div_le_div_iff₀ den hs]
  change _ ≤ (T.card : ℝ) * _
  apply (mul_le_mul_iff_left₀ hs).mp
  nlinarith only [H]

/-- **Expansion after adjoining the original set.**
Fix a finite simple $d$-regular graph with $d>0$ and decidable adjacency. Assume that on all
real vectors with zero coordinate sum, the squared norm of the adjacency image is at most
$\lambda^2$ times the squared norm of the input. If $S$ is nonempty with density $\alpha$, the
number of vertices in $S\cup N(S)$ divided by $|S|$ is at least $d^2/(\alpha
d^2+(1-\alpha)\lambda^2)$. Here $N(S)$ consists of vertices adjacent to at least one member of
$S$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.10(1), p. 229. -/
theorem union_ratio {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) {L : ℝ}
    (hL : IsSpectralBound (G.adjMatrix ℝ) L) (S : Finset V) (hS : S.Nonempty) :
    let a := (S.card : ℝ) / Fintype.card V
    (d : ℝ) ^ 2 / (a * d ^ 2 + (1 - a) * L ^ 2) ≤ (neighbors G S ∪ S).card / (S.card : ℝ) := by
  intro a
  apply (open_ratio G hd hr hL S hS).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (subset_union_left (s₂ := S))

/-- **Open-neighborhood ratio using the random-walk normalization.**
Let $G$ be a finite positive-degree $d$-regular graph and let $\rho$ bound the norm of its
normalized adjacency $A/d$ on zero-sum vectors, as in `IsSpectralExpander`. For a nonempty
vertex set of density $\alpha$, the open-neighborhood expansion is at least
$1/(\alpha+(1-\alpha)\rho^2)$. This uses $d\rho$, not $\rho$, as the adjacency norm bound.

Sources: R. M. Tanner (1984), via D. A. Spielman, *Spectral Graph Theory*, Lecture 10
"Properties of Expanders" (October 2, 2009), §10.3, Theorem 10.3.1, p. 10-4, for this
open-neighborhood bound, with $\epsilon=\rho$ (not read; unverified).
V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.10(1), p. 229, for the bound stated for $|N(S)\cup S|$ with the unnormalized $\lambda=d\rho$. -/
theorem normalized_open_ratio {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) {ρ : ℝ} (h : IsSpectralExpander G d ρ)
    (S : Finset V) (hS : S.Nonempty) :
    let a := (S.card : ℝ) / Fintype.card V
    1 / (a + (1 - a) * ρ ^ 2) ≤ (neighbors G S).card / (S.card : ℝ) := by
  intro a
  apply le_trans _ (open_ratio G hd h.1 h.2.2 S hS)
  apply le_of_eq
  change _ = (d : ℝ) ^ 2 / (a * d ^ 2 + (1 - a) * (d * ρ) ^ 2)
  rw [show a * d ^ 2 + (1 - a) * (d * ρ) ^ 2 = (d : ℝ) ^ 2 * (a + (1 - a) * ρ ^ 2) by ring]
  field_simp

private theorem ram_den {a d L : ℝ} (ha : 0 ≤ a) (hd : 1 ≤ d) (hL : 0 ≤ L)
    (hRam : L ≤ 2 * √(d - 1)) : a * d ^ 2 + (1 - a) * L ^ 2 ≤ a * d ^ 2 + 4 * (d - 1) := by
  have h := pow_le_pow_left₀ hL hRam 2
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hd)] at h
  nlinarith only [h, mul_nonneg ha (sq_nonneg L)]

private theorem den_pos {V : Type*} [Fintype V] {d : ℕ} (hd : 0 < d) (S : Finset V)
    (hS : S.Nonempty) (L : ℝ) :
    let a := (S.card : ℝ) / Fintype.card V
    0 < a * d ^ 2 + (1 - a) * L ^ 2 := by
  intro a
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hS.card_pos.trans_le S.card_le_univ
  have ha : a ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast S.card_le_univ)
  exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hs hn) (sq_pos_of_pos (by exact_mod_cast hd)))
    (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg L))

/-- **Small-set expansion from a Ramanujan bound.**
In a finite $d$-regular simple graph with $d>0$, suppose the unnormalized mean-zero adjacency
norm is at most $0\le\lambda\le2\sqrt{d-1}$. Let $S$ be nonempty with density at most $c/d$,
where $c\ge0$. Its open neighborhood expands by a factor of at least $d/(4+c)$. The square
root uses real subtraction; $d$ is at least one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.10(2), p. 229 asks for additive loss from $d/4$
at small density. The finite bound proved here is $d/(4+c)$ for the open neighbourhood at
density at most $c/d$. -/
theorem ramanujan_ratio {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) {L c : ℝ}
    (hL : IsSpectralBound (G.adjMatrix ℝ) L) (hL0 : 0 ≤ L) (hRam : L ≤ 2 * √((d : ℝ) - 1))
    (hc : 0 ≤ c) (S : Finset V) (hS : S.Nonempty) (hsmall : S.card / (Fintype.card V : ℝ) ≤ c / d) :
    (d : ℝ) / (4 + c) ≤ (neighbors G S).card / (S.card : ℝ) := by
  let a := (S.card : ℝ) / Fintype.card V
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hx : a * (d : ℝ) ≤ c := (le_div_iff₀ hd').mp hsmall
  apply le_trans _ (open_ratio G hd hr hL S hS)
  rw [div_le_div_iff₀ (by positivity) (den_pos hd S hS L)]
  have hden : a * d ^ 2 + (1 - a) * L ^ 2 ≤ d * (4 + c) := by
    have h := ram_den ha h₁ hL0 hRam
    nlinarith only [h, mul_le_mul_of_nonneg_right hx hd'.le]
  calc _ ≤ (d : ℝ) * (d * (4 + c)) := mul_le_mul_of_nonneg_left hden hd'.le
       _ = _ := by ring

/-- **Multiplicative slack at density proportional to inverse degree.**
For a finite $d$-regular simple graph of positive degree with unnormalized mean-zero bound
$0\le\lambda\le2\sqrt{d-1}$, fix $\gamma>0$. Every nonempty $S$ of density at most
$16\gamma/d$ satisfies $|N(S)|\ge(1/4-\gamma)d|S|$. Here the loss from $d/4$ is $\gamma d$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.10(2), p. 229 asks for additive loss $\gamma$
from $d/4$. Here density at most $16\gamma/d$ gives the different, multiplicative bound
$(1/4-\gamma)d$ on the open-neighbour ratio. -/
theorem ramanujan_mul_slack {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) {L γ : ℝ}
    (hL : IsSpectralBound (G.adjMatrix ℝ) L) (hL0 : 0 ≤ L) (hRam : L ≤ 2 * √((d : ℝ) - 1))
    (hγ : 0 < γ) (S : Finset V) (hS : S.Nonempty)
    (hsmall : S.card / (Fintype.card V : ℝ) ≤ 16 * γ / d) :
    (1 / 4 - γ) * d * S.card ≤ ((neighbors G S).card : ℝ) := by
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h := ramanujan_ratio G hd hr hL hL0 hRam (by positivity) S hS hsmall
  apply (le_div_iff₀ hs).mp (le_trans _ h)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (Nat.cast_nonneg d (α := ℝ)) (sq_nonneg γ)]

/-- **Additive slack at an explicit smaller density.**
Suppose a finite simple graph is $d$-regular with $d>0$ and has unnormalized mean-zero bound
$0\le\lambda\le2\sqrt{d-1}$. For $\gamma>0$ and nonempty $S$ of density at most
$(4+16\gamma)/d^2$, the open neighborhood has size at least $(d/4-\gamma)|S|$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.7, Exercise 11.10(2), p. 229 (stated there for $|N(S)\cup S|$ with a density cutoff $\alpha_0\ge\Omega(\gamma/d)$; the open-neighborhood bound at the cutoff $(4+16\gamma)/d^2$ is derived here). -/
theorem ramanujan_add_slack {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) {L γ : ℝ}
    (hL : IsSpectralBound (G.adjMatrix ℝ) L) (hL0 : 0 ≤ L) (hRam : L ≤ 2 * √((d : ℝ) - 1))
    (hγ : 0 < γ) (S : Finset V) (hS : S.Nonempty)
    (hsmall : S.card / (Fintype.card V : ℝ) ≤ (4 + 16 * γ) / d ^ 2) :
    ((d : ℝ) / 4 - γ) * S.card ≤ ((neighbors G S).card : ℝ) := by
  let a := (S.card : ℝ) / Fintype.card V
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : a * (d : ℝ) ^ 2 ≤ 4 + 16 * γ := (le_div_iff₀ (sq_pos_of_pos hd')).mp hsmall
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hden := ram_den ha h₁ hL0 hRam
  have hcomp : a * d ^ 2 + (1 - a) * L ^ 2 ≤ 4 * d + 16 * γ := by linarith
  apply (le_div_iff₀ hs).mp (le_trans _ (open_ratio G hd hr hL S hS))
  calc _ ≤ (d : ℝ) ^ 2 / (4 * d + 16 * γ) := by
         rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg γ]
       _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (den_pos hd S hS L) hcomp

end MathlibExt.Combinatorics.SpectralNeighbor
