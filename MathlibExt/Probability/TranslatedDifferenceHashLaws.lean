/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Rat
public import MathlibExt.Complexity.AffineHash
import Mathlib.Tactic

/-!
# Hashing by independent input and output translations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, and Construction 3.23 and Proposition 3.24, p. 65. The source
defines pairwise independence and proves it for random affine maps on a finite field. Random
shifts of a fixed table and the finite-difference characterization are separate results here.
-/

open Finset Equiv MathlibExt.Complexity.AffineHash

namespace MathlibExt.Probability.TranslatedDifferenceHashLaws

variable {G H : Type*} [AddGroup G] [AddGroup H]

/-- **Translate a fixed function.**
For additive groups $G,H$, a seed $(u,v)$ sends $x$ to $f(x+u)+v$. Both shifts are on the
right; neither commutativity nor an algebraic property of $f$ is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, uses a slope and an offset. The fixed-function translation
family studied here has different seed parameters. -/
@[expose] public def translate (f : G → H) (s : G × H) (x : G) := f (x + s.1) + s.2

/-- **Left difference at a displacement.**
For $d,z∈G$ the output increment is $f(d+z)-f(z)$ in $H$. With right random shifts this
orientation works even for groups in which addition does not commute.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, solves two affine value equations. Here a difference of the base
function controls the two prescribed outputs. -/
@[expose] public def diff (f : G → H) (d z : G) := f (d + z) - f z

variable [Fintype G] [Fintype H] [DecidableEq H]
local notation "N" => Fintype.card G
local notation "M" => Fintype.card H

/-- **Difference profile.**
For a finite input group, count the starting points $z$ giving output increment $e$ at
displacement $d$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, tests individual joint atoms. This finite profile counts those
atoms for translated functions. -/
@[expose] public def profile (f : G → H) (d : G) (e : H) :=
  (univ.filter fun z ↦ diff f d z = e).card

/-- **Exact ordered output-pair probability.**
For uniform independent translations over finite groups of orders $N,M$, the seed count
at inputs $x,y$ and targets $a,b$ is exactly the profile at $(y-x,b-a)$. Dividing by $NM$
gives the probability. The formula includes repeated inputs with their consistency constraint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, counts affine seeds. Here the preimages are in bijection with a
difference fiber whose size may vary with both increments. -/
public theorem joint (f : G → H) (x y : G) (a b : H) :
    let C := (univ.filter fun s ↦ translate f s x = a ∧ translate f s y = b).card
    C = profile f (y - x) (b - a) ∧ (C : ℚ) / Fintype.card (G × H) =
      profile f (y - x) (b - a) / ((N : ℚ) * M) := by
  intro C
  have he : C = profile f (y - x) (b - a) := by
    apply card_bij' (fun s _ ↦ x + s.1) (fun z _ ↦ (-x + z,-f z + a))
    · intro s hs; obtain ⟨hx, hy⟩ := (mem_filter.mp hs).2
      simp only [mem_filter, mem_univ, true_and, ← hx, ← hy, translate, diff, ← add_assoc,
        sub_add_cancel,
        add_sub_add_right_eq_sub]
    · intro z hz; have hh := (mem_filter.mp hz).2
      change f ((y - x) + z) - f z = b - a at hh
      apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
      simp only [translate, ← add_assoc, add_neg_cancel, zero_add,
        ← sub_eq_add_neg]; exact ⟨by simp, by rw [hh, sub_add_cancel]⟩
    · rintro ⟨u, v⟩ hs; have hx := (mem_filter.mp hs).2.1
      change f (x + u) + v = a at hx; simp [← hx, ← add_assoc]
    · intro z _; simp [← add_assoc]
  exact ⟨he, by rw [he, Fintype.card_prod, Nat.cast_mul]⟩

/-- **Uniform marginal at every input.**
Fix any input and any prescribed output. For each of the $N$ input shifts there is exactly
one output shift giving that value, so the probability is $1/M$, even for constant $f$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, requires uniform marginals. For this family they result from the
free output translation, independently of its difference profile. -/
public theorem marginal (f : G → H) (x : G) (a : H) :
    ((univ.filter fun s ↦ translate f s x = a).card : ℚ) / Fintype.card (G × H) = 1 / M := by
  have h := (joint f x x a a).2
  simpa [profile, diff, Fintype.card_prod, Nat.cast_mul, div_mul_eq_div_div] using h

/-- **Pairwise independence of the translated family, unfolded.**
For finite additive groups $G,H$ with $|H|=M$ and a function $f : G\to H$, the family of
translates of $f$, with seed uniform on $G\times H$, is pairwise independent in the sense of
`IsPairwiseIndependent` exactly when, for all distinct inputs $x,y$ and all targets $a,b$, the
fraction of seeds $s$ with $f$ translated by $s$ sending $x$ to $a$ and $y$ to $b$ is $1/M^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, defines pairwise independence of a hash family. -/
public theorem isPairwiseIndependent_translate_iff (f : G → H) :
    IsPairwiseIndependent (translate f) ↔
      ∀ x y : G, x ≠ y → ∀ a b : H,
        ((univ.filter fun s ↦ translate f s x = a ∧ translate f s y = b).card : ℚ) /
          Fintype.card (G × H) = 1 / (M : ℚ) ^ 2 := by
  simp only [IsPairwiseIndependent, jointProbability, jointCount, Prod.mk.injEq,
    Fintype.card_prod (α := H), Nat.cast_mul, one_div, sq]

/-- **Pairwise uniformity is equivalent to balanced differences.**
For finite additive groups $G,H$ of orders $N,M$, the translated family of $f$ is pairwise
independent (at distinct inputs every ordered target pair has probability $1/M^2$) exactly
when, for each nonzero displacement $d$ and every increment $e$, the profile count at $(d,e)$
times $M$ equals $N$ (a cross-multiplied form, so no divisibility assumption is hidden).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, gives the pairwise criterion. This equivalent finite-difference
test for right translations is proved here. -/
public theorem balanced (f : G → H) :
    IsPairwiseIndependent (translate f) ↔ ∀ d : G, d ≠ 0 → ∀ e : H, profile f d e * M = N := by
  rw [isPairwiseIndependent_translate_iff]
  have eqn (x y : G) (a b : H) := (joint f x y a b).2
  simp_rw [eqn]; have hN : (N : ℚ) ≠ 0 := by positivity
  have hM : (M : ℚ) ≠ 0 := by positivity
  have cross (c : ℕ) : (c : ℚ) / ((N : ℚ) * M) = 1 / (M : ℚ) ^ 2 ↔ c * M = N := by
    rw [div_eq_div_iff (by positivity) (by positivity), sq]; constructor
    · intro hh
      exact_mod_cast mul_right_cancel₀ hM (by linear_combination hh : ((c : ℚ) * M) * M = N * M)
    · intro hh; have := congrArg (Nat.cast (R := ℚ)) hh; push_cast at this
      linear_combination M * this
  simp_rw [cross]; constructor
  · intro h d hd e; simpa using h 0 d (Ne.symm hd) 0 e
  · intro h x y hxy a b; exact h _ (sub_ne_zero.mpr hxy.symm) _

/-- **Balanced means equal fiber sizes, not merely full support.**
For a fixed displacement in finite additive groups of sizes $N,M$, the difference counts
sum to $N$. They are all equal exactly when each count multiplied by $M$ equals $N$.
In that case $M$ divides $N$, since even the zero output increment has the required count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, specifies uniform values. Here equal difference multiplicities
and their divisibility condition are derived by counting. -/
public theorem equal_sizes (f : G → H) (d : G) :
    (∑ e, profile f d e) = N ∧ ((∀ e, profile f d e = profile f d 0) ↔
      ∀ e, profile f d e * M = N) ∧ ((∀ e, profile f d e * M = N) → M ∣ N) := by
  have hs : ∑ e, profile f d e = N := by
    simpa [profile] using sum_card_fiberwise_eq_card_filter univ univ (diff f d)
  refine ⟨hs, ⟨fun h e ↦ ?_, fun h e ↦
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos ((h e).trans (h 0).symm)⟩,
    fun h ↦ ⟨_, (h 0).symm.trans (mul_comm ..)⟩⟩
  rw [← hs]; simp_rw [h]; simp [mul_comm]

/-- **Collision probability.**
For any two inputs the chance of equal outputs is the fraction of input shifts whose
increment is zero, that is, the profile count at $(y-x,0)$ divided by $N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, p. 64, distinguishes collision control from prescribed pair probabilities. The precise
zero-increment formula here concerns translated hashes. -/
public theorem collision (f : G → H) (x y : G) :
    ((univ.filter fun s ↦ translate f s x = translate f s y).card : ℚ) / Fintype.card (G × H) =
      profile f (y - x) 0 / (N : ℚ) := by
  let E := univ.filter fun s ↦ translate f s x = translate f s y
  have he : E.card = M * profile f (y - x) 0 := by
    rw [show M * profile f (y - x) 0 = ∑ _a : H, profile f (y - x) 0 by simp]
    have hE : E.card = ∑ a : H, (E.filter fun s ↦ translate f s x = a).card := by
      simpa using (sum_card_fiberwise_eq_card_filter E univ (fun s ↦ translate f s x)).symm
    rw [hE]
    calc _ = ∑ a : H, (univ.filter fun s ↦ translate f s x = a ∧ translate f s y = a).card := by
             apply Finset.sum_congr rfl; intro a _; congr 1; ext s; simp [E]; grind
         _ = _ := Finset.sum_congr rfl fun a _ ↦ by simpa using (joint f x y a a).1
  change (E.card : ℚ) / _ = _; rw [he, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]; field_simp

/-- **Ordered atom mass.**
For finite additive input and output groups, divide the count of seeds giving two
prescribed values by the total seed count. The two shifts are uniform and independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, compares this mass with $1/M^2$. Here the underlying experiment
uses input and output translations of a fixed function. -/
@[expose] public def atom (f : G → H) (x y : G) (a b : H) : ℚ :=
  ((univ.filter fun s ↦ translate f s x = a ∧ translate f s y = b).card : ℚ) / Fintype.card (G × H)

/-- **The atom mass is the joint probability of the translated family.**
For finite additive groups $G,H$, the atom mass of $f$ at inputs $x,y$ and targets $a,b$ equals
`jointProbability` of the family of translates of $f$ at the same inputs and targets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, uses these joint probabilities. -/
public theorem atom_eq_jointProbability (f : G → H) (x y : G) (a b : H) :
    atom f x y a b = jointProbability (translate f) x y a b := by
  simp only [atom, jointProbability, jointCount, Prod.mk.injEq]

/-- **Exact worst absolute pair deviation.**
For a nontrivial finite input group of order $N$ and a finite output group of order $M$,
the worst absolute deviation from $1/M^2$ is the largest $|M C-N|/(NM^2)$ over profile
entries $C$ at nonzero displacements. This is an attained maximum, not a union bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64, gives the exact independence benchmark. The two-sided discrepancy
here is calculated directly for the translated family. -/
public theorem worst [Nontrivial G] [DecidableEq G] (f : G → H) :
    let P := (univ.erase (0 : G)) ×ˢ (univ : Finset H)
    let err (z : G × H) : ℚ := |(M : ℚ) * profile f z.1 z.2 - N| / (N * (M : ℚ) ^ 2)
    ∃ z ∈ P, IsGreatest {r | ∃ x y : G, x ≠ y ∧ ∃ a b : H, r = |atom f x y a b - 1 / (M : ℚ) ^ 2|}
      (err z) ∧ ∀ w ∈ P, err w ≤ err z := by
  intro P err
  have he (x y : G) (a b : H) : |atom f x y a b - 1 / (M : ℚ) ^ 2| = err (y - x, b - a) := by
    unfold atom err; rw [(joint f x y a b).2]
    have h : (profile f (y - x) (b - a) : ℚ) / (N * M) - 1 / (M : ℚ) ^ 2 =
        ((M : ℚ) * profile f (y - x) (b - a) - N) / (N * (M : ℚ) ^ 2) := by field_simp
    rw [h, abs_div, abs_of_pos (by positivity : 0 < (N : ℚ) * M ^ 2)]
  obtain ⟨d, hd⟩ := exists_ne (0 : G)
  have ne : P.Nonempty := ⟨(d, 0), by simp [P, hd]⟩
  obtain ⟨⟨z, e⟩, hz, hm⟩ := exists_max_image P err ne
  refine ⟨(z, e), hz, ⟨⟨0, z,?_, 0, e,?_⟩,?_⟩, hm⟩
  · exact Ne.symm (mem_erase.mp (mem_product.mp hz).1).1
  · simpa only [sub_zero] using (he 0 z 0 e).symm
  · rintro _ ⟨x, y, hxy, a, b, rfl⟩; rw [he]; apply hm; simp [P, sub_ne_zero.mpr hxy.symm]

/-- **One-sided approximate pair criterion.**
For any finite additive groups and nonnegative tolerance $ε$, the upper atom bound
$(1+ε)/M^2$ holds at every distinct input pair exactly when $M C≤(1+ε)N$ for every
finite-difference count at nonzero displacement. This is a pointwise, not a TV, criterion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4, p. 74, defines the one-sided atom bound above. The profile test for translated
functions is the specialization proved here. -/
public theorem approximate (f : G → H) (ε : ℚ) :
    (∀ x y : G, x ≠ y → ∀ a b : H, atom f x y a b ≤ (1 + ε) / (M : ℚ) ^ 2) ↔
      ∀ d : G, d ≠ 0 → ∀ e : H, (profile f d e : ℚ) * M ≤ (1 + ε) * N := by
  have eqn (x y : G) (a b : H) := (joint f x y a b).2
  simp only [atom]; simp_rw [eqn]
  have he (c : ℕ) : (c : ℚ) / ((N : ℚ) * M) ≤ (1 + ε) / (M : ℚ) ^ 2 ↔
      (c : ℚ) * M ≤ (1 + ε) * N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), sq, ← mul_assoc, ← mul_assoc,
      mul_le_mul_iff_left₀ (by positivity : 0 < (M : ℚ))]
  simp_rw [he]; constructor
  · intro h d hd e; simpa using h 0 d hd.symm 0 e
  · intro h x y hn a b; exact h _ (sub_ne_zero.mpr hn.symm) _

/-- **Permutation differences when the groups have equal order.**
If the finite groups $G$ and $H$ have the same order $M$, the translated family of
$f : G\to H$ is pairwise independent (at distinct inputs every ordered target pair has
probability $1/M^2$) if and only if, for every nonzero displacement $d$, the difference map
$z\mapsto f(d+z)-f(z)$ is a bijection from $G$ to $H$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, gives unique seeds for affine interpolation. The bijections
required for translations are the difference maps instead. -/
public theorem permutations (f : G → H) (hcard : N = M) :
    IsPairwiseIndependent (translate f) ↔ ∀ d : G, d ≠ 0 → Function.Bijective (diff f d) := by
  rw [balanced f]
  constructor
  · intro h d hd; apply (Fintype.bijective_iff_surjective_and_card _).mpr; refine ⟨?_, hcard⟩
    intro e; have hh := h d hd e; rw [hcard] at hh
    have hp : profile f d e ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hh; exact Fintype.card_ne_zero hh.symm
    obtain ⟨z, hz⟩ := card_pos.mp (Nat.pos_of_ne_zero hp); exact ⟨z, (mem_filter.mp hz).2⟩
  · intro h d hd e; obtain ⟨z, hz⟩ := (h d hd).surjective e
    have hh : (univ.filter fun w ↦ diff f d w = e) = {z} := by
      ext w; simp [← hz, (h d hd).injective.eq_iff]
    simp [profile, hh, hcard]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- **Translated squaring in odd order.**
For a finite field $K$ of odd cardinality $q$, the translated family of the square map
$z\mapsto z^2$ is pairwise independent: at distinct inputs every ordered target pair has
probability $1/q^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, p. 65, use uniform slopes and offsets. The
translated-square construction and odd-order test are ours. -/
public theorem odd_square (hq : Odd (Fintype.card K)) :
    IsPairwiseIndependent (translate fun z : K ↦ z ^ 2) := by
  -- Every nonzero difference of the square map is a permutation: it is affine with nonzero
  -- linear coefficient `2 * d` and constant term `d ^ 2`.
  apply (permutations _ rfl).mpr; intro d hd
  have h2 : (2 : K) ≠ 0 := by
    intro he
    have hc := (CharP.charP_iff_prime_eq_zero (R := K) Nat.prime_two).mpr (by exact_mod_cast he)
    have hz := FiniteField.even_card_of_char_two (ringChar.eq_iff.mpr hc)
    exact (Nat.not_even_iff_odd.mpr hq) (Nat.even_iff.mpr hz)
  let e := (Equiv.mulLeft₀ (2 * d) (mul_ne_zero h2 hd)).trans (Equiv.addRight (d ^ 2))
  have he : diff (fun z : K ↦ z ^ 2) d = e := by
    funext z; change (d + z) ^ 2 - z ^ 2 = 2 * d * z + d ^ 2; ring
  rw [he]; exact e.bijective

/-- **Translated squaring in characteristic two.**
For a finite field $K$ of characteristic two and cardinality $q$, the profile of the square
map at a displacement $d$ is $q$ at the increment $d^2$ and $0$ at every other increment, and
the translated family of the square map is not pairwise independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, proves pairwise independence for the affine family, not for
input/output translates of squaring. This obstruction is local. -/
public theorem binary_square [CharP K 2] :
    (∀ d e : K, profile (fun z : K ↦ z ^ 2) d e = if d ^ 2 = e then Fintype.card K else 0) ∧
    ¬IsPairwiseIndependent (translate fun z : K ↦ z ^ 2) := by
  have he (d z : K) : diff (fun z : K ↦ z ^ 2) d z = d ^ 2 := by
    simp [diff, add_sq, CharP.ofNat_eq_zero K 2]
  constructor
  · intro d e; by_cases h : d ^ 2 = e <;> simp [profile, he, h]
  · intro h; have bij := (permutations _ rfl).mp h 1 one_ne_zero
    exact zero_ne_one (bij.injective ((he 1 0).trans (he 1 1).symm))

/-- **A characteristic-two obstruction for every base function.**
Let $K$ be a finite field of characteristic two and $f : K\to K$ any function. For all
$d,z\in K$ the $d$-difference of $f$ at $d+z$ equals the $d$-difference at $z$, and the
translated family of $f$ is not pairwise independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, uses varying field slopes. This obstruction is specific to
translates of one fixed function and does not apply to that family. -/
public theorem binary_obstruction [CharP K 2] (f : K → K) :
    (∀ d z, diff f d (d + z) = diff f d z) ∧
    ¬IsPairwiseIndependent (translate f) := by
  have he (d z) : diff f d (d + z) = diff f d z := by
    simp [diff, ← add_assoc, CharTwo.add_self_eq_zero, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  refine ⟨he, fun h ↦ ?_⟩
  have hi := ((permutations f rfl).mp h 1 one_ne_zero).injective (he 1 0)
  simp at hi

end MathlibExt.Probability.TranslatedDifferenceHashLaws
