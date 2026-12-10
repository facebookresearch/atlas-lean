/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum

/-!
# Dehn–Sommerville equations for Eulerian simplicial complexes

A finite simplicial complex `K` (empty face included) is Eulerian of rank `d + 1` when its facets
all have `d` vertices and, for every face `F`, the signed count `∑ (-1)^(#G - #F)` of the faces
`G ⊇ F` is `(-1)^(d - #F)`. For nonempty `K` these are exactly the conditions for the poset of
faces of `K`, ordered by inclusion and with a top element adjoined, to be an Eulerian poset of rank
`d + 1`: its intervals below the top are boolean, with Möbius function `(-1)^(#G - #F)`, and the
Möbius function from `F` to the top is `-∑ (-1)^(#G - #F)`.

The face numbers of an Eulerian complex satisfy the Dehn–Sommerville equations, which we state in
two equivalent forms, following Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., §3.16:

* `sum_card_facesOfCard_mul_X_sub_one_pow`: equation (3.73);
* `hVector_eq_hVector_sub`: the h-vector is symmetric (Theorem 3.16.9 with equation (3.77)).
-/

@[expose] public section

open Finset Polynomial

namespace MathlibExt.Combinatorics.EulerianComplex

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-- **Eulerian simplicial complex.** A finite family $K$ of finite subsets of $\mathbb{N}$ is
Eulerian of rank $d + 1$ when every facet of $K$ (a member of $K$ maximal under inclusion) has
exactly $d$ elements, and, for every $F \in K$,
$$\sum_{G \in K,\ F \subseteq G} (-1)^{\#G - \#F} = (-1)^{d - \#F}.$$ -/
def IsEulerian (K : Finset (Finset ℕ)) (d : ℕ) : Prop :=
  (∀ F, IsFacet K F → F.card = d) ∧
    ∀ F ∈ K, ∑ G ∈ K with F ⊆ G, (-1 : ℤ) ^ (G.card - F.card) = (-1) ^ (d - F.card)

/-- **The h-vector of a simplicial complex.** For a finite family $K$ of finite subsets of
$\mathbb{N}$ and natural numbers $d$ and $j$,
$$h_j = \sum_{i=0}^{j} (-1)^{j-i} \binom{d-i}{j-i} W_i,$$
where $W_i$ is the number of members of $K$ with exactly $i$ elements, and $d - i$ is read as $0$
when $i > d$. -/
def hVector (K : Finset (Finset ℕ)) (d j : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1),
    (-1 : ℤ) ^ (j - i) * ((d - i).choose (j - i) : ℤ) * ((facesOfCard K i).card : ℤ)

/-! ### Auxiliary identities -/

private lemma neg_one_pow_sub_mul_pow {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) * (-1) ^ b = (-1) ^ a := by
  rw [← pow_add, Nat.sub_add_cancel h]

/-- Every face of a finite family whose facets have `d` elements has at most `d` elements. -/
private lemma card_le_of_isFacet {K : Finset (Finset ℕ)} {d : ℕ}
    (hpure : ∀ F, IsFacet K F → F.card = d) {G : Finset ℕ} (hG : G ∈ K) : G.card ≤ d := by
  obtain ⟨M, hM, hmax⟩ := (K.filter (G ⊆ ·)).exists_max_image Finset.card
    ⟨G, mem_filter.2 ⟨hG, subset_rfl⟩⟩
  rw [mem_filter] at hM
  have hfacet : IsFacet K M := by
    refine ⟨hM.1, fun H hH hMH => ?_⟩
    have := hmax H (mem_filter.2 ⟨hH, hM.2.trans hMH⟩)
    exact (Finset.eq_of_subset_of_card_le hMH this).symm
  exact (card_le_card hM.2).trans (hpure M hfacet).le

/-- A sum over the members of `K` of a function of their size, grouped by size. -/
private lemma sum_card_eq {R : Type*} [AddCommMonoid R] {K : Finset (Finset ℕ)} {n : ℕ}
    (hK : ∀ G ∈ K, G.card ≤ n) (g : ℕ → R) :
    ∑ G ∈ K, g G.card = ∑ i ∈ range (n + 1), (facesOfCard K i).card • g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))
    (fun G hG => mem_range.2 (Nat.lt_succ_of_le (hK G hG)))]
  refine sum_congr rfl fun i _ => ?_
  rw [facesOfCard, Finset.sum_congr rfl (fun G hG => by rw [(mem_filter.1 hG).2]), sum_const]

/-- The Euler relations summed over the faces with `i` elements. -/
private lemma sum_neg_one_pow_mul_choose {K : Finset (Finset ℕ)} {d : ℕ}
    (hK : IsSimplicialComplex K) (hE : IsEulerian K d) (i : ℕ) :
    ∑ G ∈ K, (-1 : ℤ) ^ G.card * (G.card.choose i : ℤ) =
      (-1) ^ d * ((facesOfCard K i).card : ℤ) := by
  have hle := fun G hG => card_le_of_isFacet hE.1 (G := G) hG
  -- the relation at a single face, without the shift by `#F`
  have hF : ∀ F ∈ K, ∑ G ∈ K with F ⊆ G, (-1 : ℤ) ^ G.card = (-1) ^ d := by
    intro F hF
    have h := congrArg (· * (-1 : ℤ) ^ F.card) (hE.2 F hF)
    simp only [sum_mul] at h
    rw [neg_one_pow_sub_mul_pow (hle F hF)] at h
    rw [← h]
    refine sum_congr rfl fun G hG => ?_
    rw [neg_one_pow_sub_mul_pow (card_le_card (mem_filter.1 hG).2)]
  calc ∑ G ∈ K, (-1 : ℤ) ^ G.card * (G.card.choose i : ℤ)
      = ∑ G ∈ K, ∑ F ∈ facesOfCard K i, if F ⊆ G then (-1 : ℤ) ^ G.card else 0 := by
        refine sum_congr rfl fun G hG => ?_
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        rw [← Finset.card_powersetCard i G]
        congr 1
        ext F
        simp only [facesOfCard, mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨⟨hK G hG F h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    _ = ∑ F ∈ facesOfCard K i, ∑ G ∈ K with F ⊆ G, (-1 : ℤ) ^ G.card := by
        rw [sum_comm]
        refine sum_congr rfl fun F _ => ?_
        rw [sum_filter]
    _ = (-1) ^ d * ((facesOfCard K i).card : ℤ) := by
        rw [sum_congr rfl fun F (hFi : F ∈ facesOfCard K i) => hF F (mem_filter.1 hFi).1,
          sum_const, nsmul_eq_mul, mul_comm]

private lemma neg_one_pow_mul_pow {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ a * (-1) ^ b = (-1) ^ (a - b) := by
  rw [← neg_one_pow_sub_mul_pow h, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma X_sub_one_eq : (X - 1 : ℤ[X]) = X + C (-1) := by
  rw [C_neg, C_1, sub_eq_add_neg]

private lemma coeff_X_sub_one_pow (m n : ℕ) :
    ((X - 1 : ℤ[X]) ^ m).coeff n = (-1) ^ (m - n) * (m.choose n : ℤ) := by
  rw [X_sub_one_eq, coeff_X_add_C_pow]

private lemma coeff_one_sub_X_pow (m n : ℕ) :
    ((1 - X : ℤ[X]) ^ m).coeff n = (-1) ^ n * (m.choose n : ℤ) := by
  have h : (1 - X : ℤ[X]) = C (-1) * (X - 1) := by rw [C_neg, C_1]; ring
  rw [h, mul_pow, ← C_pow, coeff_C_mul, coeff_X_sub_one_pow, ← mul_assoc]
  rcases le_or_gt n m with hnm | hnm
  · rw [neg_one_pow_mul_pow (Nat.sub_le m n), Nat.sub_sub_self hnm]
  · simp [Nat.choose_eq_zero_of_lt hnm]

/-- The binomial identity behind the Dehn–Sommerville equations. -/
private lemma sum_choose_mul_X_pow_mul_one_sub_X_pow {k d : ℕ} (hkd : k ≤ d) :
    ∑ i ∈ range (d + 1), (k.choose i : ℤ[X]) * (X ^ i * (1 - X) ^ (d - i)) =
      (1 - X) ^ (d - k) := by
  have h := add_pow (X : ℤ[X]) (1 - X) k
  rw [add_sub_cancel, one_pow] at h
  have h' := congrArg (· * (1 - X : ℤ[X]) ^ (d - k)) h
  simp only [one_mul, sum_mul] at h'
  rw [h', ← sum_subset (range_subset_range.2 (Nat.succ_le_succ hkd))]
  · refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show d - i = (k - i) + (d - k) by omega, pow_add]
    ring
  · intro i _ hi
    rw [mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- The polynomial $\sum_{G \in K} X^{\#G} (1 - X)^{d - \#G}$, whose coefficients form the
h-vector. -/
private noncomputable def hPoly (K : Finset (Finset ℕ)) (d : ℕ) : ℤ[X] :=
  ∑ G ∈ K, X ^ G.card * (1 - X) ^ (d - G.card)

/-- The polynomial $\sum_{G \in K} (X - 1)^{d - \#G}$, the reverse of `hPoly`. -/
private noncomputable def hPolyRev (K : Finset (Finset ℕ)) (d : ℕ) : ℤ[X] :=
  ∑ G ∈ K, (X - 1) ^ (d - G.card)

/-- The contribution of a face with `k` elements to `h_j`. -/
private def term (d j k : ℕ) : ℤ :=
  if k ≤ j then (-1) ^ (j - k) * ((d - k).choose (j - k) : ℤ) else 0

private lemma coeff_hPoly (K : Finset (Finset ℕ)) (d j : ℕ) :
    (hPoly K d).coeff j = ∑ G ∈ K, term d j G.card := by
  rw [hPoly, finsetSum_coeff]
  refine sum_congr rfl fun G _ => ?_
  rw [coeff_X_pow_mul', term]
  split_ifs <;> simp [coeff_one_sub_X_pow]

private lemma hVector_eq_sum_term {K : Finset (Finset ℕ)} {d j : ℕ}
    (hK : ∀ G ∈ K, G.card ≤ d) (hj : j ≤ d) :
    hVector K d j = ∑ G ∈ K, term d j G.card := by
  rw [sum_card_eq hK, hVector, ← sum_subset (range_subset_range.2 (Nat.succ_le_succ hj))]
  · refine sum_congr rfl fun i hi => ?_
    rw [term, ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hi)), nsmul_eq_mul]
    ring
  · intro i _ hi
    rw [mem_range, not_lt] at hi
    rw [term, ite_eq_right (by omega), smul_zero]

private lemma coeff_hPolyRev {K : Finset (Finset ℕ)} {d j : ℕ}
    (hK : ∀ G ∈ K, G.card ≤ d) (hj : j ≤ d) :
    (hPolyRev K d).coeff (d - j) = ∑ G ∈ K, term d j G.card := by
  rw [hPolyRev, finsetSum_coeff]
  refine sum_congr rfl fun G hG => ?_
  have hGd := hK G hG
  rw [coeff_X_sub_one_pow, term]
  split_ifs with hGj
  · rw [show d - G.card - (d - j) = j - G.card by omega,
      Nat.choose_symm_of_eq_add (show d - G.card = (d - j) + (j - G.card) by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

private lemma hPoly_eq_hPolyRev {K : Finset (Finset ℕ)} {d : ℕ}
    (hK : IsSimplicialComplex K) (hE : IsEulerian K d) : hPoly K d = hPolyRev K d := by
  have hle := fun G hG => card_le_of_isFacet hE.1 (G := G) hG
  -- the face numbers in terms of the Euler relations
  have hW : ∀ i, ((facesOfCard K i).card : ℤ[X]) =
      ∑ G ∈ K, (-1) ^ d * (-1) ^ G.card * (G.card.choose i : ℤ[X]) := by
    intro i
    have h := congrArg (fun z : ℤ => ((-1) ^ d * z : ℤ)) (sum_neg_one_pow_mul_choose hK hE i)
    simp only [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h
    have h' := congrArg (Int.cast : ℤ → ℤ[X]) h
    push_cast at h'
    rw [← h', mul_sum]
    exact sum_congr rfl fun G _ => by ring
  calc hPoly K d
      = ∑ i ∈ range (d + 1), ((facesOfCard K i).card : ℤ[X]) * (X ^ i * (1 - X) ^ (d - i)) := by
        rw [hPoly, sum_card_eq hle (fun i => (X : ℤ[X]) ^ i * (1 - X) ^ (d - i))]
        exact sum_congr rfl fun i _ => nsmul_eq_mul _ _
    _ = ∑ G ∈ K, (-1) ^ d * (-1) ^ G.card *
          ∑ i ∈ range (d + 1), (G.card.choose i : ℤ[X]) * (X ^ i * (1 - X) ^ (d - i)) := by
        simp only [hW, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun G _ => sum_congr rfl fun i _ => by ring
    _ = hPolyRev K d := by
        rw [hPolyRev]
        refine sum_congr rfl fun G hG => ?_
        rw [sum_choose_mul_X_pow_mul_one_sub_X_pow (hle G hG)]
        have h := neg_one_pow_mul_pow (hle G hG)
        have h' := congrArg (Int.cast : ℤ → ℤ[X]) h
        push_cast at h'
        rw [h', ← mul_pow, show (-1 : ℤ[X]) * (1 - X) = X - 1 by ring]

/-! ### The Dehn–Sommerville equations -/

/-- **Dehn–Sommerville equations for face numbers.** Let $K$ be a finite simplicial complex on
vertices in $\mathbb{N}$ that is Eulerian of rank $d + 1$: every facet of $K$ has exactly $d$
elements and $\sum_{G \in K,\ F \subseteq G} (-1)^{\#G - \#F} = (-1)^{d - \#F}$ for every
$F \in K$. Let $W_i$ be the number of members of $K$ with exactly $i$ elements. Then, as
polynomials in $X$ with integer coefficients,
$$\sum_{i=0}^{d} W_i (X - 1)^i = \sum_{i=0}^{d} (-1)^{d-i} W_i X^i.$$

Source: R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed. (version of 15 July 2011),
§3.16, equation (3.73), stated there, as an identity in a variable $m$, for an Eulerian poset $P$
of rank $d + 1$ such that $P$ minus its top element is simplicial, $W_i$ being the number of
elements of $P$ of rank $i$.
The case stated here is that of the poset of members of $K$, ordered by inclusion, with a top
element adjoined; for nonempty $K$ the hypotheses above say exactly that it is such a poset. -/
theorem sum_card_facesOfCard_mul_X_sub_one_pow {K : Finset (Finset ℕ)} {d : ℕ}
    (hK : IsSimplicialComplex K) (hE : IsEulerian K d) :
    ∑ i ∈ range (d + 1), C ((facesOfCard K i).card : ℤ) * (X - 1) ^ i =
      ∑ i ∈ range (d + 1), C ((-1) ^ (d - i) * ((facesOfCard K i).card : ℤ)) * X ^ i := by
  have hle := fun G hG => card_le_of_isFacet hE.1 (G := G) hG
  ext m
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_sub_one_pow, coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  rw [sum_ite_eq, ← sum_card_eq (R := ℤ) hle (fun i => (-1) ^ (i - m) * (i.choose m : ℤ)) |>.trans
    (sum_congr rfl fun i _ => by rw [nsmul_eq_mul, mul_comm])]
  split_ifs with hm
  · have hmd : m ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have h := congrArg (· * (-1 : ℤ) ^ m) (sum_neg_one_pow_mul_choose hK hE m)
    simp only [sum_mul] at h
    rw [mul_right_comm, neg_one_pow_mul_pow hmd] at h
    rw [← h]
    refine sum_congr rfl fun G _ => ?_
    rcases le_or_gt m G.card with hmG | hmG
    · rw [mul_right_comm, neg_one_pow_mul_pow hmG]
    · simp [Nat.choose_eq_zero_of_lt hmG]
  · refine sum_eq_zero fun G hG => ?_
    have : G.card < m := by have := hle G hG; simp only [mem_range] at hm; omega
    simp [Nat.choose_eq_zero_of_lt this]

/-- **Dehn–Sommerville equations.** Let $K$ be a finite simplicial complex on vertices in
$\mathbb{N}$ that is Eulerian of rank $d + 1$: every facet of $K$ has exactly $d$ elements and
$\sum_{G \in K,\ F \subseteq G} (-1)^{\#G - \#F} = (-1)^{d - \#F}$ for every $F \in K$. Then for
every natural number $j \le d$, the h-vector of $K$ satisfies $h_j = h_{d-j}$, where
$h_j = \sum_{i=0}^{j} (-1)^{j-i} \binom{d-i}{j-i} W_i$ and $W_i$ is the number of members of $K$
with exactly $i$ elements.

Source: R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed. (version of 15 July 2011),
§3.16, Theorem 3.16.9 with equation (3.77), stated there for an Eulerian poset $P$ of rank $d + 1$
such that $P$ minus its top element is simplicial: there $W_i$ is the number of elements of $P$ of
rank $i$, and the $h_i$ are defined by
$\sum_{i=0}^{d} W_i (x-1)^{d-i} = \sum_{i=0}^{d} h_i x^{d-i}$, which expands to the formula above.
The case stated here is that of the poset of members of $K$, ordered by inclusion, with a top
element adjoined; for nonempty $K$ the hypotheses above say exactly that it is such a poset. -/
theorem hVector_eq_hVector_sub {K : Finset (Finset ℕ)} {d j : ℕ}
    (hK : IsSimplicialComplex K) (hE : IsEulerian K d) (hj : j ≤ d) :
    hVector K d j = hVector K d (d - j) := by
  have hle := fun G hG => card_le_of_isFacet hE.1 (G := G) hG
  rw [hVector_eq_sum_term hle (Nat.sub_le d j), ← coeff_hPoly, hPoly_eq_hPolyRev hK hE,
    coeff_hPolyRev hle hj, hVector_eq_sum_term hle hj]

end MathlibExt.Combinatorics.EulerianComplex
