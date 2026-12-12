/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Fixed-center agreement moments for Reed–Solomon evaluation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15, p. 140;
§5.2, Definition 5.18, p. 141. The source gives the distance and asymptotic list bound of the
full-field Reed–Solomon code and defines strict agreement lists. These exact finite moments on
distinct evaluation sites and their list-count consequences are proved here; they do not implement
a list decoder. -/

@[expose] public section

namespace InformationTheory.ReedSolomonMoments

open Polynomial Finset
variable {F : Type*} [Field F] {n k : ℕ}

/-- **Polynomial represented by the message.**
The $k$ coefficients run from degree zero through $k-1$. This is the standard linear
equivalence with polynomials of degree strictly less than $k$, so at $k=0$ there is
exactly one message, representing the zero polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15(1), p. 140; this uses its coefficient encoding with $k=d+1$ for the book's degree parameter $d$. -/
noncomputable def poly (m : Fin k → F) : F[X] := ((degreeLTEquiv F k).symm m).val

/-- **Agreement positions with a fixed received word.**
On the specified $n$ field sites, collect the indices where evaluating this message gives
the received symbol. The sites are assumed distinct in the counting theorems, and the
received word need not be the evaluation of a message.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Definition 5.18, p. 141; that definition uses agreement fractions. This set retains the individual matching positions. -/
noncomputable def agreement [DecidableEq F] (v r : Fin n → F) (m : Fin k → F) :=
  univ.filter fun i ↦ (poly m).eval (v i) = r i

private noncomputable def restriction (v : Fin n → F) (s : Finset (Fin n)) :
    (Fin k → F) →ₗ[F] (s → F) := LinearMap.pi fun i ↦
  (leval (v i.val)).comp ((degreeLT F k).subtype.comp (degreeLTEquiv F k).symm.toLinearMap)

private lemma onto (v : Fin n ↪ F) (s : Finset (Fin n)) (hs : s.card ≤ k) :
    Function.Surjective (restriction (k := k) (v : Fin n → F) s) := by
  intro a; let w (i : Fin n) := if h : i ∈ s then a ⟨i, h⟩ else 0
  let p := Lagrange.interpolate s v w
  have hp : p.degree < k := (Lagrange.degree_interpolate_lt w v.injective.injOn).trans_le
    (by exact_mod_cast hs)
  let u : degreeLT F k := ⟨p, mem_degreeLT.mpr hp⟩
  refine ⟨degreeLTEquiv F k u, ?_⟩; funext i
  change (((degreeLTEquiv F k).symm ((degreeLTEquiv F k) u)).val).eval (v i.val) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (Lagrange.eval_interpolate_at_node w v.injective.injOn i.property).trans
    (by simp [w])

variable [Fintype F] [DecidableEq F]

/-- **Fixed-subset fiber count.**
For distinct sites, specifying the received values on a subset of size $j\le k$ leaves
exactly $q^{k-j}$ coefficient messages over a $q$-element field. This includes the empty
subset; no condition is placed on received symbols outside it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15, p. 140; the source describes polynomial evaluation. Here interpolation and rank-nullity give the exact fiber size at chosen sites. -/
theorem fiber (v : Fin n ↪ F) (r : Fin n → F) (s : Finset (Fin n)) (hs : s.card ≤ k) :
    (univ.filter fun m : Fin k → F ↦ s ⊆ agreement v r m).card = Fintype.card F ^ (k - s.card) := by
  classical
  let L := restriction (k := k) (v : Fin n → F) s
  obtain ⟨m, hm⟩ := onto v s hs (fun i ↦ r i.val)
  have eq (u : Fin k → F) : s ⊆ agreement v r u ↔ L u = L m := by
    rw [show L m = _ from hm]; constructor
    · intro h; funext i; exact (mem_filter.mp (h i.property)).2
    · intro h i hi; exact mem_filter.mpr ⟨mem_univ _, congrFun h ⟨i, hi⟩⟩
  have hd := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr (onto v s hs)] at hd
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hd
  let e : {u // s ⊆ agreement v r u} ≃ L.ker :=
    (Equiv.subtypeEquivRight eq).trans (L.toAddMonoidHom.fiberEquivKer m)
  rw [← Fintype.card_subtype, Fintype.card_congr e, Module.card_eq_pow_finrank (K := F)]
  congr 1; omega

private lemma double_count (v : Fin n ↪ F) (r : Fin n → F) (j : ℕ) :
    (∑ m : Fin k → F, (agreement v r m).card.choose j) =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard j,
        (univ.filter fun m : Fin k → F ↦ s ⊆ agreement v r m).card := by
  let U := (univ : Finset (Fin n)).powersetCard j
  have one (m : Fin k → F) : (agreement v r m).powersetCard j = U.filter (· ⊆ agreement v r m) := by
    ext s; simp [U, mem_powersetCard, and_comm]
  simp_rw [← card_powersetCard, one, card_filter]; rw [sum_comm]

/-- **Binomial agreement moments at an arbitrary received word.**
Over a finite field with $q$ elements, sum $\binom{A}{j}$ over all degree-bounded messages, where
$A$ is the number of matching sites with the fixed word. For $j\le k$ this equals $\binom nj
q^{k-j}$. The identity also holds when $j>n$ in this range: both sides vanish. At order zero it
counts every message.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15, p. 140
and §5.2, Definition 5.18, p. 141; the exact binomial moments here refine the agreement statistic,
not the source's Johnson-bound calculation. -/
theorem moments (v : Fin n ↪ F) (r : Fin n → F) (j : ℕ) (hj : j ≤ k) :
    (∑ m : Fin k → F, (agreement v r m).card.choose j) = n.choose j * Fintype.card F ^ (k - j) := by
  let U := (univ : Finset (Fin n)).powersetCard j
  rw [double_count]
  calc _ = ∑ _s ∈ U, Fintype.card F ^ (k - j) := by
             apply sum_congr rfl; intro s hs; have hj' := (mem_powersetCard.mp hs).2
             rw [fiber v r s (hj' ▸ hj), hj']
       _ = _ := by simp [U, card_powersetCard]

/-- **An overdetermined fiber has zero or one message.**
Over a finite field with $q$ elements, at $j\ge k$ specified sites, interpolate the received
symbols using the unique polynomial of degree below $j$. Exactly one message matches when that
polynomial has degree below $k$, and none matches otherwise. This test concerns the chosen sites
only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15, p. 140; the root-count principle there motivates uniqueness. The exact consistency test at arbitrary subsets is given here. -/
theorem large_fiber (v : Fin n ↪ F) (r : Fin n → F) (s : Finset (Fin n)) (hs : k ≤ s.card) :
    (univ.filter fun m : Fin k → F ↦ s ⊆ agreement v r m).card =
      if (Lagrange.interpolate s v r).degree < k then 1 else 0 := by
  let P := Lagrange.interpolate s v r
  have eq (m : Fin k → F) : s ⊆ agreement v r m ↔ poly m = P := by
    constructor
    · intro H; apply Lagrange.eq_interpolate_of_eval_eq _ v.injective.injOn
      · exact (mem_degreeLT.mp ((degreeLTEquiv F k).symm m).property).trans_le
          (by exact_mod_cast hs)
      · exact fun i hi ↦ (mem_filter.mp (H hi)).2
    · intro H i hi; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
      rw [H]; exact Lagrange.eval_interpolate_at_node r v.injective.injOn hi
  split_ifs with h
  · let u : degreeLT F k := ⟨P, mem_degreeLT.mpr h⟩
    have one : (univ.filter fun m : Fin k → F ↦ s ⊆ agreement v r m) = {degreeLTEquiv F k u} := by
      ext m; simp only [mem_filter, mem_univ, true_and, mem_singleton, eq]
      rw [← LinearEquiv.symm_apply_eq]; exact ⟨fun H ↦ Subtype.ext H, congrArg Subtype.val⟩
    rw [one, card_singleton]
  · apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro m _ H
    apply h; change P.degree < _; rw [← (eq m).mp H]
    exact mem_degreeLT.mp ((degreeLTEquiv F k).symm m).property

/-- **Higher moments count consistent subsets.**
Over a field, for $j\ge k$ the moment at any received word is exactly the number of size-$j$
subsets on which the interpolation test passes. Unlike the lower moments, these counts can depend
on the center. In particular this formula counts zero when no subset is compatible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Definition 5.18, p. 141; this center-dependent moment identity is proved here rather than asserted by the list definition. -/
theorem higher (v : Fin n ↪ F) (r : Fin n → F) (j : ℕ) (hj : k ≤ j) :
    (∑ m : Fin k → F, (agreement v r m).card.choose j) =
      (((univ : Finset (Fin n)).powersetCard j).filter fun s ↦
        (Lagrange.interpolate s v r).degree < k).card := by
  rw [double_count, card_filter]; apply sum_congr rfl; intro s hs
  exact large_fiber v r s (hj.trans_eq (mem_powersetCard.mp hs).2.symm)

omit [Fintype F] [DecidableEq F] in
/-- **Evaluate directly from the message coordinates.**
At one field element the output is the sum of the $k$ coefficient terms in increasing
powers of the site. The empty message evaluates to zero everywhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15(1), p. 140; this links the library's bounded polynomials to the coefficient encoder in the book. -/
theorem symbol (m : Fin k → F) (x : F) : (poly m).eval x = ∑ i, m i * x ^ (i : ℕ) := by
  change (∑ i : Fin k, monomial i.val (m i)).eval x = _
  simp only [eval_finsetSum, eval_monomial]

/-- **Moment sequence at an encoded word, including the zero word.**
Over a finite field with $q$ elements, if the received word is itself encoded by a message, the
low-order moment formula extends to every $j$ with natural subtraction in $q^{k-j}$. For $j>k$
each consistent subset has a unique matching message and, at this center, every subset is
consistent. This differs from the higher moments of an external deep hole.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15, p. 140; the source's distance is a codeword-to-codeword property. The complete moment sequence at encoded centers is computed here. -/
theorem at_codeword (v : Fin n ↪ F) (u : Fin k → F) (j : ℕ) :
    let r := fun i ↦ (poly u).eval (v i)
    (∑ m : Fin k → F, (agreement v r m).card.choose j) = n.choose j * Fintype.card F ^ (k - j) := by
  intro r; by_cases hj : j ≤ k
  · exact moments v r j hj
  · rw [double_count, Nat.sub_eq_zero_of_le (le_of_not_ge hj), pow_zero, mul_one]
    have hd : (poly u).degree < k := mem_degreeLT.mp ((degreeLTEquiv F k).symm u).property
    apply (sum_eq_card_nsmul (b := 1) ?_).trans (by simp)
    intro s hs; have hk : k ≤ s.card := (le_of_not_ge hj).trans_eq (mem_powersetCard.mp hs).2.symm
    have eq := Lagrange.eq_interpolate (f := poly u) (s := s) v.injective.injOn
      (hd.trans_le (by exact_mod_cast hk))
    rw [large_fiber v r s hk]; exact ite_eq_left (eq ▸ hd)

/-- **Factorial-moment upper bounds for lists.**
Over a finite field with $q$ elements, for a fixed received word keep messages with at least $T$
matching sites. Each such message contributes at least $\binom Tj$ to moment $j\le k$. When $j\le
T$ the positive divisor gives an integer quotient bound, usable at any threshold (including zero
with $j=0$).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15(3), p. 140
and §5.2, Definition 5.18, p. 141; this bound uses subset moments and is not the Johnson bound
stated for full-field evaluations in the proposition. -/
theorem list_bound (v : Fin n ↪ F) (r : Fin n → F) (T j : ℕ) (hj : j ≤ k) (hT : j ≤ T) :
    (univ.filter fun m : Fin k → F ↦ T ≤ (agreement v r m).card).card ≤
      n.choose j * Fintype.card F ^ (k - j) / T.choose j := by
  let L := univ.filter (fun m : Fin k → F ↦ T ≤ (agreement v r m).card)
  apply (Nat.le_div_iff_mul_le (Nat.choose_pos hT)).mpr
  calc L.card * T.choose j = ∑ _ ∈ L, T.choose j := by simp
       _ ≤ ∑ m ∈ L, (agreement v r m).card.choose j :=
         sum_le_sum fun m hm ↦ Nat.choose_le_choose j (mem_filter.mp hm).2
       _ ≤ ∑ m, (agreement v r m).card.choose j := sum_le_sum_of_subset (subset_univ _)
       _ = _ := moments v r j hj

omit [Fintype F] in
/-- **Strict relative agreement cutoff.**
Over a field, for positive length and nonnegative $ε$, Vadhan's strict agreement test keeps
exactly those messages with at least $\lfloor εn\rfloor+1$ matches. At $ε=1$ the list is empty,
not the set of exact matches. No algorithm for enumerating the list is claimed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2, Definition 5.18, p. 141; the strict convention comes from the definition, and this integer translation is used here. -/
theorem strict_cutoff (v r : Fin n → F) (m : Fin k → F) {ε : ℝ} (he : 0 ≤ ε) (hn : 0 < n) :
    ε < ((agreement v r m).card : ℝ) / n ↔ ⌊ε * n⌋₊ + 1 ≤ (agreement v r m).card := by
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn), Nat.succ_le_iff, Nat.floor_lt (by positivity)]

omit [Fintype F] in
/-- **Every center can be matched in at least the smaller of the dimension and length.**
Over a field, prescribe any $\min(k,n)$ sites and interpolate. There always exists a message
agreeing there, even when $k=0$ or when $k$ exceeds the number of sites. Thus every received word
has distance at most $n-\min(k,n)$ from the message image.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15, p. 140; the source gives the distance between codewords, whereas this interpolation bound concerns distance to an arbitrary received word. -/
theorem attainable (v : Fin n ↪ F) (r : Fin n → F) (k : ℕ) :
    ∃ m : Fin k → F, min k n ≤ (agreement v r m).card := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := min k n)
    (by rw [card_univ, Fintype.card_fin]; exact min_le_right k n)
  obtain ⟨m, hm⟩ := onto v s (hs ▸ min_le_left k n) (fun i ↦ r i.val)
  refine ⟨m, hs ▸ card_le_card ?_⟩; intro i hi
  exact mem_filter.mpr ⟨mem_univ _, congrFun hm ⟨i, hi⟩⟩

omit [Fintype F] in
/-- **Exact maximum agreement at a degree-$k$ center.**
Over a finite field with $q$ elements, evaluate a polynomial of degree exactly $k$ at the sites
(in particular any monic one of that degree). Its difference from a message is nonzero of degree
$k$. No message agrees more than $\min(k,n)$ times and some message attains equality. Hence such
centers are deep holes attaining the preceding worst-case distance bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15(2), p. 140;
the source uses a root bound for distance between codewords. Here that argument is applied to an
external polynomial center together with interpolation. -/
theorem deep (v : Fin n ↪ F) (g : F[X]) (hg : g.degree = k) :
    let r := fun i ↦ g.eval (v i)
    (∀ m : Fin k → F, (agreement v r m).card ≤ min k n) ∧
      ∃ m : Fin k → F, (agreement v r m).card = min k n := by
  intro r
  have cap (m : Fin k → F) : (agreement v r m).card ≤ min k n := by
    let p := g - poly m
    have hp : p.degree = k := (degree_sub_eq_left_of_degree_lt (hg ▸
      (mem_degreeLT.mp ((degreeLTEquiv F k).symm m).property) :
      (poly m).degree < g.degree)).trans hg
    have g0 : p ≠ 0 := by intro h; simp [h] at hp
    apply le_min _ ((card_le_univ _).trans_eq (Fintype.card_fin _))
    calc _ = ((agreement v r m).image v).card := (card_image_of_injective _ v.injective).symm
         _ ≤ p.natDegree := card_le_degree_of_subset_roots (by
           intro x hx; change x ∈ (agreement v r m).image v at hx
           obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
           apply (mem_roots g0).mpr; have eq := (mem_filter.mp hi).2
           change (g - poly m).eval (v i) = 0; rw [eval_sub, eq]; exact sub_self _)
         _ = k := natDegree_eq_of_degree_eq_some hp
  obtain ⟨m, hm⟩ := attainable v r k; exact ⟨cap, m, le_antisymm (cap m) hm⟩

private lemma binom_expand {R : Type*} [CommRing R] (U : R) {a k : ℕ} (ha : a ≤ k) :
    (U + 1) ^ a = ∑ j ∈ range (k + 1), U ^ j * (a.choose j : R) := by
  rw [add_pow]; simp only [one_pow, mul_one]
  refine sum_subset (range_mono (Nat.succ_le_succ ha)) fun j _ hj ↦ ?_
  have h := Nat.choose_eq_zero_of_lt (show a < j by simpa using hj)
  simp [h]

/-- **Recover the generating function when all agreements are at most $k$.**
Over a finite field with $q$ elements, fix any received word with this cap. Sum $T^A$ over
messages according to their agreement counts $A$. The polynomial is exactly the sum of the known
binomial moments times $(T-1)^j$ for $0\le j\le k$. This inversion can be evaluated in any
commutative ring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15 and §5.2, Definition 5.18, pp. 140–141; this moment-inversion identity is proved here, not asserted in the source. -/
theorem inverted {R : Type*} [CommRing R] (T : R) (v : Fin n ↪ F) (r : Fin n → F)
    (cap : ∀ m : Fin k → F, (agreement v r m).card ≤ k) :
    (∑ m : Fin k → F, T ^ (agreement v r m).card) =
      ∑ j ∈ range (k + 1), (T - 1) ^ j * ((n.choose j * Fintype.card F ^ (k - j) : ℕ) : R) := by
  have ex (m : Fin k → F) := binom_expand (T - 1) (cap m)
  simp only [sub_add_cancel] at ex
  simp_rw [ex]; rw [sum_comm]; apply sum_congr rfl; intro j hj
  rw [← mul_sum, ← Nat.cast_sum, moments v r j (by simpa using hj)]

/-- **Full agreement distribution of a degree-$k$ center.**
Over a field, for $r_i=g(v_i)$ with $\deg g=k$, the exact count at agreement $a$ is the signed
binomial sum below. Terms with $j<a$ vanish, as do terms with $j>n$. Hamming distance is $n-a$.
The expression is an integer because inversion uses signs, but equals a natural count. There is
no monicity or restriction to a full-length evaluation set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15, p. 140; the distance statement there concerns codewords. This entire external-center distribution is obtained here by binomial inversion. -/
theorem distribution (v : Fin n ↪ F) (g : F[X]) (hg : g.degree = k) (a : ℕ) :
    let r := fun i ↦ g.eval (v i)
    ((univ.filter fun m : Fin k → F ↦ (agreement v r m).card = a).card : ℤ) =
      ∑ j ∈ range (k + 1), (-1 : ℤ) ^ (j - a) * (j.choose a : ℤ) *
        ((n.choose j * Fintype.card F ^ (k - j) : ℕ) : ℤ) := by
  intro r; have cap m := ((deep v g hg).1 m).trans (min_le_left ..)
  have H := congrArg (fun p : ℤ[X] ↦ p.coeff a) (inverted X v r cap)
  simp only [finsetSum_coeff, coeff_X_pow] at H
  have term (j : ℕ) (M : ℕ) : (((X - 1 : ℤ[X]) ^ j * (M : ℤ[X])).coeff a) =
      (-1 : ℤ) ^ (j - a) * j.choose a * M := by
    rw [mul_comm, coeff_natCast_mul, show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow]; ring
  simp only [term] at H
  simpa only [eq_comm (a := a), sum_boole] using H

/-- **Hamming distance shells, including out-of-range requests.**
Over a finite field with $q$ elements, at every received word, the count at distance $s\le n$ is
the count at agreement $n-s$. Distances above $n$ give zero, not the zero-agreement count from
truncated subtraction. This turns the signed inversion at a deep hole into its full distance
distribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15 and §5.2, Definition 5.18, pp. 140–141; this converts the local agreement enumerator into mismatch counts at a fixed center. -/
theorem distance_shell (v r : Fin n → F) (k s : ℕ) :
    (univ.filter fun m : Fin k → F ↦ hammingDist (fun i ↦ (poly m).eval (v i)) r = s).card =
      if s ≤ n then (univ.filter fun m : Fin k → F ↦ (agreement v r m).card = n-s).card else 0 := by
  have H (m : Fin k → F) := card_filter_add_card_filter_not (s := univ)
    (fun i ↦ (poly m).eval (v i) = r i)
  simp only [card_univ, Fintype.card_fin] at H
  split_ifs with h
  · congr 1; apply filter_congr; intro m _; specialize H m
    simp only [hammingDist, agreement, ne_eq]; omega
  · apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr; intro m _ he
    specialize H m; simp only [hammingDist, ne_eq] at he; omega

/-- **Closest shell and the impossible high-agreement tail.**
Over a finite field with $q$ elements, for a received word from an exact degree-$k$ polynomial,
precisely $\binom nk$ messages agree at $k$ sites and none agree more. For $k\le n$ this is the
nearest shell, meeting the order-$k$ moment bound. If $k>n$ the displayed count is zero, not a
nearest-shell claim.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Proposition 5.15, p. 140 and §5.2, Definition 5.18, p. 141; these sharp external-center counts are local consequences of interpolation and the root bound. -/
theorem last_shell (v : Fin n ↪ F) (g : F[X]) (hg : g.degree = k) :
    let r := fun i ↦ g.eval (v i)
    (univ.filter fun m : Fin k → F ↦ (agreement v r m).card = k).card = n.choose k ∧
    (univ.filter fun m : Fin k → F ↦ k < (agreement v r m).card) = ∅ := by
  intro r; have cap (m : Fin k → F) : (agreement v r m).card ≤ k :=
    ((deep v g hg).1 m).trans (min_le_left ..)
  have h (m : Fin k → F) : (agreement v r m).card.choose k =
      if (agreement v r m).card = k then 1 else 0 := by
    rcases (cap m).lt_or_eq with hl | he
    · simp [hl.ne, Nat.choose_eq_zero_of_lt hl]
    · simp [he]
  constructor
  · simpa only [h, sum_boole, Nat.cast_id, Nat.sub_self, pow_zero, mul_one] using
      moments v r k le_rfl
  · exact filter_eq_empty_iff.mpr fun m _ hm ↦ (cap m).not_gt hm

end InformationTheory.ReedSolomonMoments
