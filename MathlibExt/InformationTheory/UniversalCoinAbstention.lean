/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal fixed-block fair extraction with abstention from an unknown coin

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170. Vadhan uses parity blocks for approximate extraction from
independent bits with bounded biases. Separately, the same edition, p. 167 (not read;
unverified), gives von Neumann's single-pair procedure, the case $n=M=2$ up to label names.
Neither is the general fixed-block success frontier, which uses a common unknown bias and
permits abstention; it is proved here.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.UniversalCoinAbstention

open Finset Polynomial

variable {n M : ℕ}

/-- **A fixed coin block.** Record exactly the positions of heads in $n$ flips; every binary
word corresponds to exactly one such subset, including the empty word at length zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, starts with independent bits. The subset encoding here is for iid tosses
of one coin. -/
abbrev Word (n : ℕ) := Finset (Fin n)

/-- **Weight type.** Collect all words with exactly $j$ heads. Its cardinality is $\binom nj$;
the type is empty for $j>n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, analyzes block parities rather than types. This partition is used here
for exact fixed-block extraction. -/
def slice (n j : ℕ) : Finset (Word n) := univ.powersetCard j

/-- **Probability of a particular word of weight $j$.** For $0\le p\le1$ this is the product
law of independent flips, each with probability $p$ of heads. It is not the probability of the
whole type; the binomial multiplicity is not included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, allows unequal biases. Here the common bias is essential for all words
of a type to share this mass. -/
noncomputable def weight (n : ℕ) (p : ℝ) (j : ℕ) := p^j * (1-p)^(n-j)

/-- **Successful output atom.** Sum the iid word probabilities for which the deterministic
rule returns the chosen symbol. The additional value `none` represents abort, not an output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, does not permit abort. These subprobability masses implement exact
fairness conditional on success in the present model. -/
noncomputable def atom (f : Word n → Option (Fin M)) (p : ℝ) (y : Fin M) :=
  ∑ w ∈ univ.filter (f · = some y), weight n p w.card

/-- **Number of words of a given type used for one symbol.** Every accepted word is counted
in exactly one such cell. Rejected words are omitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, gives approximate output. These counts are introduced here to
characterize exactness at every bias. -/
def cell (f : Word n → Option (Fin M)) (j : ℕ) (y : Fin M) :=
  ((slice n j).filter (f · = some y)).card

private lemma typeSum (f : Word n → Option (Fin M)) (p : ℝ) (y : Fin M) :
    atom f p y = ∑ j ∈ range (n+1), (cell f j y : ℝ) * weight n p j := by
  let good := univ.filter (f · = some y)
  have H := sum_fiberwise_of_maps_to' (s := good) (t := range (n+1)) (g := card)
    (fun w _ ↦ mem_range.mpr (by have h := card_le_univ w; simpa using h)) (weight n p)
  have hs j : good.filter (card · = j) = (slice n j).filter (f · = some y) := by
    ext w; simp [good, slice, and_comm]
  simpa only [hs, sum_const, nsmul_eq_mul, cell, atom, good] using H.symm

private lemma independent (n : ℕ) (c : ℕ → ℝ)
    (zero : ∀ p : ℝ, 0 < p → p < 1 → ∑ j ∈ range (n+1), c j * weight n p j = 0) :
    ∀ j ≤ n, c j = 0 := by
  let P : ℝ[X] := ∑ j ∈ range (n+1), C (c j) * X^j
  have root (t : ℝ) (ht : 0 < t) : P.IsRoot t := by
    let d := 1+t
    have hd : 0 < d := by dsimp [d]; linarith
    have h := zero (t/d) (div_pos ht hd) ((div_lt_one hd).mpr (by dsimp [d]; linarith))
    have he (j : ℕ) (hj : j ∈ range (n+1)) : d^n * (c j * weight n (t/d) j) = c j * t^j := by
      have hcomp : 1-t/d = 1/d := by dsimp [d]; field_simp; ring
      have H : d^n = d^j * d^(n-j) := by rw [← pow_add]; congr 1; have := mem_range.mp hj; omega
      rw [H, weight, hcomp, div_pow, div_pow, one_pow]; field_simp
    change eval t P = 0; simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← sum_congr rfl he, ← mul_sum, h, mul_zero]
  have hP := P.eq_zero_of_infinite_isRoot ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ root t ht)
  intro j hj; have h := congrArg (fun Q : ℝ[X] ↦ Q.coeff j) hP
  simpa [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mem_range.mpr (Nat.lt_succ_of_le hj)] using h

/-- **Fair at every bias exactly when every weight type is balanced.** Equal unconditional
masses for all successful symbols mean exact conditional uniformity whenever success has
positive mass. Requiring this for every $0<p<1$ is equivalent to identical per-output counts
at each weight. The same implication need not hold at only one prescribed bias.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, is an approximate no-abort construction. The exact iid characterization
via a polynomial in the odds ratio is proved here. -/
theorem fair_iff (f : Word n → Option (Fin M)) :
    (∀ p : ℝ, 0 < p → p < 1 → ∀ y z, atom f p y = atom f p z) ↔
      ∀ j ≤ n, ∀ y z, cell f j y = cell f j z := by
  constructor
  · intro h j hj y z
    apply Nat.cast_injective (R := ℝ)
    exact sub_eq_zero.mp (independent n (fun j ↦ (cell f j y : ℝ) - cell f j z) (fun p hp hq ↦ by
      simp only [sub_mul, sum_sub_distrib, ← typeSum]; exact sub_eq_zero.mpr (h p hp hq y z)) j hj)
  · intro h p _ _ y z; rw [typeSum, typeSum]; apply sum_congr rfl; intro j hj
    rw [h j (Nat.le_of_lt_succ (mem_range.mp hj)) y z]

/-- **Rank within a weight type.** Sort the sets of heads lexicographically by their increasing
lists of positions. The zero-based rank is a bijection from the type onto its integer interval.
The order is fixed independently of the unknown bias and of any random coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, uses parity rather than enumeration. This explicit rank is part of the
fixed-block construction given here. -/
def rank (n j : ℕ) : (slice n j) ≃ Fin (slice n j).card := by
  let key := fun w : Word n ↦ w.sort (· ≤ ·)
  have hk : Function.Injective key := fun w v h ↦ by simpa [key] using congrArg List.toFinset h
  exact (@Finset.orderIsoOfFin _ (LinearOrder.lift' key hk) (slice n j) _ rfl).toEquiv.symm

/-- **Assign complete groups of ranks.** On $R$ ranks, output each of the $M$ symbols once per
complete group of $M$, and abort for all residual ranks. The decomposition into complete groups
and remainder is by ordinary integer division. For $M=0$ the formal map always aborts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, has no rejection step. This quotient/remainder allocation is used here
for universal exactness, not for approximate block parities. -/
def allocate (R M : ℕ) (i : Fin R) : Option (Fin M) :=
  let e : (Fin (R/M) × Fin M) ⊕ Fin (R%M) ≃ Fin R :=
    ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (by rw [Nat.mul_comm]; exact Nat.div_add_mod R M))
  (e.symm i).elim (fun z ↦ some z.2) (fun _ ↦ none)

private lemma allocCount (R M : ℕ) (y : Fin M) : #{i | allocate R M i = some y} = R/M := by
  let e : (Fin (R/M) × Fin M) ⊕ Fin (R%M) ≃ Fin R :=
    ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (by rw [Nat.mul_comm]; exact Nat.div_add_mod R M))
  have he i : allocate R M (e i) = i.elim (fun z ↦ some z.2) (fun _ ↦ none) := by
    change (e.symm (e i)).elim _ _ = _; rw [e.symm_apply_apply]
  rw [card_eq_sum_ones, sum_filter, ← e.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, he, Sum.elim_inl, Sum.elim_inr]
  simp [sum_ite_eq']

/-- **Bias-oblivious block rule.** Read exactly $n$ input bits. Rank their heads set inside its
weight type, then assign this rank to one of the outputs or abort. The same map works for every
bias; the proof does not select a different rule for each probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, supplies a different approximate extractor. The ranked, abstaining
finite map is constructed here; no runtime guarantee is claimed. -/
def rule (n M : ℕ) (w : Word n) : Option (Fin M) :=
  allocate _ M (rank n w.card ⟨w, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩)

/-- **The rank rule fills every cell to capacity.** At weight $j$ it assigns exactly
$\lfloor\binom nj/M\rfloor$ words to each given output. Empty types and types smaller than
$M$ therefore give no successful outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, does not optimize fixed-length abstention. This multiplicity formula is
the attainment proof for the new optimum. -/
theorem cells_rule (j : ℕ) (y : Fin M) : cell (rule n M) j y = n.choose j / M := by
  let S := slice n j
  have hs : S.card = n.choose j := by simp [S,slice]
  have he (w : S) : rule n M w = allocate S.card M (rank n j w) := by
    obtain ⟨w,hw⟩ := w; obtain ⟨_,h⟩ := mem_powersetCard.mp hw; subst j; rfl
  change (S.filter _).card = _; rw [card_eq_sum_ones, sum_filter, ← sum_coe_sort]
  simp_rw [he]; rw [(rank n j).sum_comp (fun i ↦ if allocate S.card M i = some y then 1 else 0)]
  simpa only [sum_boole, Nat.cast_id, hs] using allocCount S.card M y

/-- **Sharp pointwise success among universally fair rules.** For $M>0$, a rule fair at all
interior biases has per-symbol type counts no larger than the rank rule. At *each* bias in
$[0,1]$ its success probability is therefore at most the rank rule's, which is precisely the
sum of $M\lfloor\binom nj/M\rfloor p^j(1-p)^{n-j}$. This also covers the two deterministic
biases by evaluation of the same polynomial, without requiring conditioning there.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
p. 167 (not read; unverified), gives von Neumann's single-pair procedure, the case $n=M=2$ up
to label names. The same edition, Proposition 6.5, p. 170, concerns approximate extraction
without abort. The general universal upper bound and simultaneous attainment at every common
bias are derived here. -/
theorem optimal (f : Word n → Option (Fin M)) (hM : 0 < M)
    (fair : ∀ p : ℝ, 0 < p → p < 1 → ∀ y z, atom f p y = atom f p z) :
    (∀ j ≤ n, ∀ y, cell f j y ≤ n.choose j / M) ∧
      (∀ p : ℝ, ∀ y z, atom (rule n M) p y = atom (rule n M) p z) ∧
      ∀ p : ℝ, p ∈ Set.Icc 0 1 →
        (∑ y, atom f p y) ≤ ∑ y, atom (rule n M) p y ∧
        (∑ y, atom (rule n M) p y) =
          ∑ j ∈ range (n+1), ↑(M * (n.choose j / M)) * weight n p j := by
  have hb := (fair_iff f).mp fair
  have bound (j : ℕ) (hj : j ≤ n) (y : Fin M) : cell f j y ≤ n.choose j / M := by
    let S := slice n j
    have eqc : ∑ z, cell f j z = M * cell f j y := by
      rw [sum_congr rfl fun z _ ↦ hb j hj z y]; simp
    have H : ∑ z, cell f j z ≤ S.card := by
      simp only [cell, card_eq_sum_ones, sum_filter]; rw [sum_comm]
      calc
        _ ≤ ∑ _w ∈ S, 1 := sum_le_sum fun w _ ↦ by cases f w <;> simp [sum_ite_eq]
        _ = _ := by simp
    rw [eqc] at H; apply (Nat.le_div_iff_mul_le hM).mpr
    simpa [S,slice,mul_comm] using H
  refine ⟨bound, fun p y z ↦ by simp only [typeSum,cells_rule], ?_⟩
  intro p hp; constructor
  · apply sum_le_sum; intro y _; rw [typeSum,typeSum]; apply sum_le_sum; intro j hj
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (cells_rule j y ▸ bound j
      (Nat.le_of_lt_succ (mem_range.mp hj)) y)) (mul_nonneg (pow_nonneg hp.1 _)
        (pow_nonneg (sub_nonneg.mpr hp.2) _))
  · simp only [typeSum,cells_rule, Nat.cast_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sum, mul_assoc]

private lemma total_weight (n : ℕ) (p : ℝ) :
    (∑ j ∈ range (n+1), (n.choose j : ℝ) * weight n p j) = 1 := by
  have h := add_pow p (1-p) n
  rw [show p+(1-p) = 1 by ring, one_pow] at h
  simpa only [weight, mul_comm (n.choose _ : ℝ)] using h.symm

/-- **Abort mass is the complement of success.** For every rule $f$ on blocks of $n$ tosses
and every real $p$, the sum of the word weights $p^{|w|}(1-p)^{n-|w|}$ over the words on which
$f$ abstains equals one minus the sum over all outputs of their atoms. This is an algebraic
identity for every real $p$, including rules that never succeed; the weights are probabilities
only for $0\le p\le1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, uses approximate output without abort. This identity accounts for the
separate failure event of the present exact procedure. -/
theorem abort_mass (f : Word n → Option (Fin M)) (p : ℝ) :
    (∑ w ∈ univ.filter (f · = none), weight n p w.card) = 1 - ∑ y, atom f p y := by
  have H := sum_fiberwise_of_maps_to' (s := (univ : Finset (Word n))) (t := range (n+1))
    (g := card) (fun w _ ↦ mem_range.mpr (by have h := card_le_univ w; simpa using h)) (weight n p)
  have hs j : univ.filter (fun w : Word n ↦ w.card = j) = slice n j := by ext; simp [slice]
  simp only [hs, slice, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin,
    total_weight] at H
  rw [eq_sub_iff_add_eq, H]; simp only [atom, sum_filter]; rw [sum_comm (s := univ) (t := univ)
    (f := fun (y : Fin M) (w : Word n) ↦ if f w = some y then weight n p w.card else 0),
    ← sum_add_distrib]; apply sum_congr rfl; intro w _
  cases f w <;> simp [sum_ite_eq]

-- With `optimal` and `abort_mass`, any rule fair at every interior bias aborts with at least
-- this mass at each `p ∈ [0, 1]`.
/-- **Abort mass of the rank rule.** For $M>0$ and $0\le p\le1$, the sum of the word weights
over the words on which the rank rule abstains is
$\sum_{j=0}^n(\binom nj\bmod M)\,p^j(1-p)^{n-j}$, including when some types are divisible by
$M$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, concerns approximate extraction from independent bits. This remainder
formula is for fixed-length exact extraction with abstention. -/
theorem remainders (n M : ℕ) (hM : 0 < M) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (∑ w ∈ univ.filter (rule n M · = none), weight n p w.card) =
      ∑ j ∈ range (n+1), ((n.choose j % M : ℕ) : ℝ) * weight n p j := by
  have fair := (fair_iff (rule n M)).mpr (fun j _ y z ↦ by rw [cells_rule,cells_rule])
  rw [abort_mass, (optimal _ hM fair).2.2 p hp |>.2]
  rw [← total_weight n p, ← sum_sub_distrib]; apply sum_congr rfl; intro j _
  have h : (M : ℝ) * (n.choose j / M : ℕ) + (n.choose j % M : ℕ) = n.choose j := by
    exact_mod_cast Nat.div_add_mod (n.choose j) M
  push_cast; linear_combination weight n p j * h.symm

/-- **Exact conditional law on success.** Fix a rule $f$, a real $p$ and an output $y$ (so
$M>0$). If every output's atom at this $p$ equals that of $y$ and their sum is positive, then
the atom of $y$ divided by that sum is $1/M$. Only equality at the given $p$ is assumed, not
fairness at every bias, and $p$ need not lie in $(0,1)$. Nothing is asserted when the sum is
not positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Proposition 6.5, p. 170, guarantees approximate unconditional output. This conditional
normalization is for the different exact-with-abort specification here. -/
theorem conditional (f : Word n → Option (Fin M)) {p : ℝ} (y : Fin M)
    (equal : ∀ z, atom f p z = atom f p y) (pos : 0 < ∑ z, atom f p z) :
    atom f p y / (∑ z, atom f p z) = (M : ℝ)⁻¹ := by
  have he : (∑ z, atom f p z) = M * atom f p y := by rw [sum_congr rfl fun z _ ↦ equal z]; simp
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  rw [← one_div, div_eq_div_iff pos.ne' hm.ne', one_mul, he, mul_comm]

end MathlibExt.InformationTheory.UniversalCoinAbstention
