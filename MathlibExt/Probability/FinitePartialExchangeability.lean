/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Partition.Finpartition
import MathlibExt.Data.Fintype.FiberTransport
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Finite partial exchangeability and counting statistics

A law of finitely many variables with finite domains is *partially exchangeable* with respect to a
statistic `T` when assignments with the same value of `T` have the same probability.
`partialExchangeability_mixture` writes such a law as the mixture of the uniform laws on the level
sets of `T`, weighted by the masses of the level sets. A decomposition of the variables into blocks
has as `decompositionWidth` the largest number of variables in a block. For binary variables
decomposed into blocks of equal size, `IsExchangeableDecomposition` says that the law is invariant
under every permutation of the blocks, and `blockCounts` records how many blocks take each
pattern.
`exchangeableDecomposition_blockCounts` shows that the block counts are a statistic of partial
exchangeability, describes and counts their values, and counts the assignments with each value.

## Main definitions

* `decompositionWidth`: the largest number of variables in a block of a decomposition.
* `IsExchangeableDecomposition`: a decomposition of binary variables into blocks is exchangeable.
* `blockCounts`: the number of blocks taking each pattern.

## Main results

* `partialExchangeability_mixture`: a partially exchangeable law is a mixture of uniform laws on
  the level sets of its statistic.
* `blockPartition_card_and_width`: a decomposition into blocks of equal size has that size as
  width.
* `exchangeableDecomposition_blockCounts`: the block counts of an exchangeable decomposition.

## Implementation notes

* Partial exchangeability of a measure `μ` with respect to `T` is
  `Function.FactorsThrough (fun x => μ {x}) T`, and the uniform law on a level set is
  `ProbabilityTheory.uniformOn`.
* A decomposition of variables indexed by `ι` into `k` blocks of `w` variables, numbered within
  each block, is an equivalence `e : ι ≃ Fin k × Fin w`: `e i = (j, r)` says that variable `i` is
  the `r`-th variable of block `j`. A general decomposition is a `Finpartition` of the variables,
  and `blockPartition e` is the one into the blocks of `e`. A count vector is a function from the
  patterns `Fin w → Bool` to `ℕ`.

## References

* [M. Niepert and G. Van den Broeck, *Tractability through Exchangeability: A New Perspective on
  Efficient Probabilistic Inference*][niepert2014tractability]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.FinitePartialExchangeability

-- The mass of a level set of a statistic of partial exchangeability is its size times the mass of
-- any of its points.
private theorem measure_preimage_eq_card_mul {Ω τ : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [DecidableEq τ] (μ : Measure Ω) (T : Ω → τ)
    (hT : Function.FactorsThrough (fun x => μ {x}) T) {t : τ} {x : Ω} (hx : T x = t) :
    μ (T ⁻¹' {t}) = (Finset.univ.filter fun y => T y = t).card * μ {x} := by
  have hset : T ⁻¹' {t} = ↑(Finset.univ.filter fun y => T y = t) := by ext; simp
  rw [hset, ← sum_measure_singleton,
    Finset.sum_congr rfl fun y hy => hT ((Finset.mem_filter.1 hy).2.trans hx.symm),
    Finset.sum_const, nsmul_eq_mul]

/-- **Partially exchangeable laws are mixtures of uniform laws on level sets.** Let $\mu$ be a
measure on a finite set $\Omega$ in which every singleton is measurable, for instance the law of
variables $X_1, \dots, X_n$ with values in finite sets $D_1, \dots, D_n$, on
$\Omega = D_1 \times \dots \times D_n$. Let $T$ be a map from $\Omega$ to a set $\mathcal T$, and
suppose that $\mu$ is partially exchangeable with respect to $T$: $T(x) = T(x')$ implies
$\mu(\{x\}) = \mu(\{x'\})$. For each value $t$ that $T$ attains, let $S_t = T^{-1}(t)$, which is
nonempty, and let $U_t$ be the uniform probability measure on $S_t$. Then

$$
\mu = \sum_{t} \mu(S_t)\, U_t,
$$

the sum running over the values $t$ that $T$ attains, and $\mu(S_t) = |S_t|\, \mu(\{x\})$ for every
$x \in S_t$.

Source: [M. Niepert and G. Van den Broeck, *Tractability through Exchangeability: A New Perspective
on Efficient Probabilistic Inference* (Definition 3, Theorem 1 and the paragraph after it,
p. 3)][niepert2014tractability], where it is stated for a probability distribution of binary
variables and a statistic with values in a finite set, with the sum over all values of the
statistic. -/
theorem partialExchangeability_mixture {Ω τ : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [DecidableEq τ] (μ : Measure Ω) (T : Ω → τ)
    (hT : Function.FactorsThrough (fun x => μ {x}) T) :
    μ = ∑ t ∈ Finset.univ.image T, μ (T ⁻¹' {t}) • uniformOn (T ⁻¹' {t}) ∧
      ∀ t x, T x = t → μ (T ⁻¹' {t}) = (Finset.univ.filter fun y => T y = t).card * μ {x} := by
  classical
  refine ⟨Measure.ext_iff_singleton.mpr fun y => ?_,
    fun t x hx => measure_preimage_eq_card_mul μ T hT hx⟩
  have hset : ∀ t, T ⁻¹' {t} = ↑(Finset.univ.filter fun z => T z = t) := fun t => by ext; simp
  have hterm : ∀ t, (μ (T ⁻¹' {t}) • uniformOn (T ⁻¹' {t})) {y} =
      if T y = t then μ {y} else 0 := by
    intro t
    have hu : uniformOn (T ⁻¹' {t}) {y} =
        ((Finset.univ.filter fun z => T z = t) ∩ {y}).card /
          (Finset.univ.filter fun z => T z = t).card := by
      rw [hset t, ← Finset.coe_singleton y, uniformOn_apply_finset]
    rw [smul_apply, smul_eq_mul, hu]
    split_ifs with h
    · have hy : y ∈ Finset.univ.filter fun z => T z = t := by simp [h]
      rw [measure_preimage_eq_card_mul μ T hT h, Finset.inter_singleton_of_mem hy,
        Finset.card_singleton, Nat.cast_one, mul_one_div, mul_comm _ (μ {y}),
        ENNReal.mul_div_cancel_right (by exact_mod_cast (Finset.card_ne_zero.2 ⟨y, hy⟩))
          (ENNReal.natCast_ne_top _)]
    · have hy : y ∉ Finset.univ.filter fun z => T z = t := by simp [h]
      rw [Finset.inter_singleton_of_notMem hy, Finset.card_empty, Nat.cast_zero,
        ENNReal.zero_div, mul_zero]
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun t _ => hterm t,
    Finset.sum_ite_eq]
  simp

variable {ι : Type*} {k w : ℕ}

/-- **Width of a variable decomposition.** Let $X_i$, for $i$ in a finite set $I$, be variables. A
decomposition of the variables is a partition $\{B_1, \dots, B_m\}$ of $I$ into nonempty, pairwise
disjoint blocks; its width is $\max_l |B_l|$, the largest number of variables in a block, and $0$
when $I$ is empty.

Source: [M. Niepert and G. Van den Broeck, *Tractability through Exchangeability: A New Perspective
on Efficient Probabilistic Inference* (Definition 4, p. 4)][niepert2014tractability]. -/
def decompositionWidth [Fintype ι] [DecidableEq ι] (P : Finpartition (Finset.univ : Finset ι)) :
    ℕ :=
  P.parts.sup Finset.card

-- The decomposition of the variables into the blocks of `e`: two variables lie in the same block
-- when `e` gives them the same block index.
@[nolint docBlame]
def blockPartition [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin k × Fin w) :
    Finpartition (Finset.univ : Finset ι) :=
  @Finpartition.ofSetoid ι _ _ (Setoid.ker fun i => (e i).1)
    (fun a b => inferInstanceAs (Decidable ((e a).1 = (e b).1)))

/-- **A decomposition into blocks of equal size has that size as width.** Let $X_i$, for $i$ in a
finite set $I$, be variables, and let
$e : I \to \{1, \dots, k\} \times \{1, \dots, w\}$ be a bijection with $k \ge 1$, where
$e(i) = (j, r)$ means that $X_i$ is the $r$-th variable of block $j$. In the decomposition of the
variables into the blocks $\{i \in I : e(i) \in \{j\} \times \{1, \dots, w\}\}$, every block has
$w$ variables, and the width of the decomposition is $w$.

Source: [M. Niepert and G. Van den Broeck, *Tractability through Exchangeability: A New Perspective
on Efficient Probabilistic Inference* (Definition 4 and the remarks after Definition 6,
p. 4)][niepert2014tractability]. -/
theorem blockPartition_card_and_width [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin k × Fin w)
    (hk : 0 < k) :
    (∀ B ∈ (blockPartition e).parts, B.card = w) ∧ decompositionWidth (blockPartition e) = w := by
  have hblock : ∀ j : Fin k,
      (Finset.univ.filter fun i => j = (e i).1).card = w := fun j => by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (e.subtypeEquiv (q := fun p : Fin k × Fin w => j = p.1) fun _ => Iff.rfl)]
    exact (Fintype.card_congr
      { toFun := fun p => p.1.2
        invFun := fun r => ⟨(j, r), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext (by exact h) rfl)
        right_inv := fun _ => rfl }).trans (Fintype.card_fin w)
  have hpart : ∀ i, (blockPartition e).part i = Finset.univ.filter fun i' => (e i).1 = (e i').1 :=
    fun i => by
      let : DecidableRel (Setoid.ker fun i => (e i).1) := fun a b =>
        inferInstanceAs (Decidable ((e a).1 = (e b).1))
      ext i'
      rw [blockPartition, Finpartition.mem_part_ofSetoid_iff_rel]
      simp
  have hcard : ∀ B ∈ (blockPartition e).parts, B.card = w := by
    intro B hB
    obtain ⟨b, hb⟩ := (blockPartition e).nonempty_of_mem_parts hB
    rw [← (blockPartition e).part_eq_of_mem hB hb, hpart b]
    exact hblock (e b).1
  refine ⟨hcard, le_antisymm (Finset.sup_le fun B hB => (hcard B hB).le) ?_⟩
  rcases Nat.eq_zero_or_pos w with hw | hw
  · exact hw.le.trans (Nat.zero_le _)
  · set i := e.symm (⟨0, hk⟩, ⟨0, hw⟩)
    have hi := (blockPartition e).part_mem.2 (Finset.mem_univ i)
    exact (hcard _ hi).symm.le.trans (Finset.le_sup (f := Finset.card) hi)

/-- **Exchangeable decomposition.** Let $X_i$, for $i$ in a finite set $I$, be binary variables,
with values $0$ and $1$ (false and true), and let $\mu$ be a measure on the assignments
$x : I \to \{0, 1\}$, for instance their law. A decomposition of the variables into $k$ blocks of
$w$ variables, numbered $1, \dots, w$ within each block, is a bijection
$e : I \to \{1, \dots, k\} \times \{1, \dots, w\}$, where $e(i) = (j, r)$ means that $X_i$ is the
$r$-th variable of block $j$, so that every block has $w$ variables. Under an assignment $x$,
block $j$ takes the word $x_j = (x(e^{-1}(j, 1)), \dots, x(e^{-1}(j, w))) \in \{0, 1\}^w$. The
decomposition is exchangeable for $\mu$ when, for every permutation $\pi$ of $\{1, \dots, k\}$
and every assignment $x$, the assignment under which each block $j$ takes the word $x_{\pi(j)}$
has the same mass as $x$:

$$
\mu(\mathbf X_1 = x_{\pi(1)}, \dots, \mathbf X_k = x_{\pi(k)}) =
\mu(\mathbf X_1 = x_1, \dots, \mathbf X_k = x_k),
$$

where $\mathbf X_j$ is the word of block $j$. With $w = 1$, each block is a single variable and
the condition is called full exchangeability.

Source: [M. Niepert and G. Van den Broeck, *Tractability through Exchangeability: A New Perspective
on Efficient Probabilistic Inference* (Definitions 2, 4 and 6 and the remarks after Definition 6,
pp. 3–4)][niepert2014tractability], where it is stated for a probability distribution. -/
def IsExchangeableDecomposition (μ : Measure (ι → Bool)) (e : ι ≃ Fin k × Fin w) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (x : ι → Bool), μ {fun i => x (e.symm (π (e i).1, (e i).2))} = μ {x}

/-- **Block counts of an assignment.** Let $X_i$, for $i$ in a set $I$, be binary variables
decomposed by a bijection $e : I \to \{1, \dots, k\} \times \{1, \dots, w\}$ into $k$ blocks of
$w$ variables, where $e(i) = (j, r)$ means that $X_i$ is the $r$-th variable of block $j$. For an
assignment $x : I \to \{0, 1\}$, this is the count vector $(c_b)_{b \in \{0,1\}^w}$ in which $c_b$
is the number of blocks $j$ whose word $(x(e^{-1}(j, 1)), \dots, x(e^{-1}(j, w)))$ is $b$.

Source: [M. Niepert and G. Van den Broeck, *Tractability through Exchangeability: A New Perspective
on Efficient Probabilistic Inference* (proof of Theorem 4, p. 4)][niepert2014tractability]. -/
def blockCounts (e : ι ≃ Fin k × Fin w) (x : ι → Bool) (b : Fin w → Bool) : ℕ :=
  (Finset.univ.filter fun j => (fun r => x (e.symm (j, r))) = b).card

-- The block words of an assignment, as an equivalence between assignments and tuples of words.
private def blockWords (e : ι ≃ Fin k × Fin w) : (ι → Bool) ≃ (Fin k → Fin w → Bool) :=
  (e.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry (Fin k) (Fin w) Bool)

private lemma blockWords_apply (e : ι ≃ Fin k × Fin w) (x : ι → Bool) (j : Fin k) (r : Fin w) :
    blockWords e x j r = x (e.symm (j, r)) := rfl

-- A multiset of `k` elements is the multiset of values of a function on `Fin k`.
private lemma exists_map_univ_eq {β : Type*} (s : Multiset β) (hs : Multiset.card s = k) :
    ∃ g : Fin k → β, Multiset.map g Finset.univ.val = s := by
  subst hs
  refine ⟨fun j => s.toList.get (j.cast (Multiset.length_toList s).symm), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList s]
  congr 1
  exact (List.ofFn_congr (Multiset.length_toList s).symm _).trans (List.ofFn_get _)

-- The size of a fiber of a function on a finite type is a multiplicity of its multiset of values.
private lemma card_filter_eq_count {α β : Type*} [Fintype α] [DecidableEq β] (g : α → β) (b : β) :
    (Finset.univ.filter fun a => g a = b).card = (Multiset.map g Finset.univ.val).count b := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun a _ => eq_comm)

-- The fiber sizes of a function on `Fin k` with values in a finite type sum to `k`, and every
-- weak composition of `k` is the vector of fiber sizes of such a function.
private lemma range_fiberCard {β : Type*} [Fintype β] [DecidableEq β] :
    Set.range (fun (g : Fin k → β) (b : β) => (Finset.univ.filter fun j => g j = b).card) =
      {c | ∑ b, c b = k} := by
  ext c
  constructor
  · rintro ⟨g, rfl⟩
    rw [Set.mem_ofPred_eq, ← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_univ (g j)),
      Finset.card_univ, Fintype.card_fin]
  · intro hc
    set s := (Sym.equivNatSumOfFintype β k).symm ⟨c, hc⟩
    obtain ⟨g, hg⟩ := exists_map_univ_eq (s : Multiset β) s.2
    refine ⟨g, funext fun b => ?_⟩
    have hcount := Sym.coe_equivNatSumOfFintype_apply_apply (α := β) (n := k) s b
    rw [Equiv.apply_symm_apply] at hcount
    simp only
    rw [card_filter_eq_count, hg]
    exact hcount.symm

-- The number of functions on `Fin k` with prescribed fiber sizes is the multinomial coefficient:
-- precomposing one of them with the `k!` permutations of `Fin k` gives each of them exactly as
-- often as the permutations that fix it, `∏ b, (c b)!` of them.
private lemma card_fiberCard_eq_multinomial {β : Type*} [Fintype β] [DecidableEq β]
    (c : β → ℕ) (hc : ∑ b, c b = k) :
    (Finset.univ.filter fun g : Fin k → β =>
        (fun b => (Finset.univ.filter fun j => g j = b).card) = c).card =
      Nat.multinomial Finset.univ c := by
  classical
  obtain ⟨g₀, hg₀⟩ : c ∈ Set.range
      (fun (g : Fin k → β) (b : β) => (Finset.univ.filter fun j => g j = b).card) := by
    rw [range_fiberCard]; exact hc
  set S := Finset.univ.filter fun g : Fin k → β =>
    (fun b => (Finset.univ.filter fun j => g j = b).card) = c with hS
  have hfiber : ∀ b, Fintype.card {j // g₀ j = b} = c b := fun b => by
    rw [Fintype.card_subtype]; exact congrFun hg₀ b
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), g₀ ∘ σ ∈ S := by
    intro σ _
    rw [hS, Finset.mem_filter, ← hg₀]
    refine ⟨Finset.mem_univ _, funext fun b => ?_⟩
    change (Finset.univ.filter fun j => (g₀ ∘ σ) j = b).card =
      (Finset.univ.filter fun j => g₀ j = b).card
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)
  have hstab : ∀ g ∈ S, (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => g₀ ∘ σ = g).card =
      ∏ b, (c b).factorial := by
    intro g hg
    rw [hS, Finset.mem_filter] at hg
    obtain ⟨p, hp⟩ := Fintype.exists_perm_of_fiber g g₀ fun b => by
      rw [hfiber, Fintype.card_subtype]; exact congrFun hg.2 b
    have hgp : g = g₀ ∘ p := funext fun j => (hp j).symm
    rw [← Finset.prod_congr rfl fun b _ => congrArg Nat.factorial (hfiber b),
      ← DomMulAct.stabilizer_card, Fintype.card_subtype]
    refine Finset.card_nbij' (fun σ => σ * p⁻¹) (fun τ => τ * p) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hσ, hgp, Function.comp_assoc,
        ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one, Function.comp_id]
    · intro τ hτ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hgp]
    · intro σ _
      simp
    · intro τ _
      simp
  have hcount : (Fintype.card (Fin k)).factorial = S.card * ∏ b, (c b).factorial := by
    rw [← Fintype.card_perm, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.sum_congr rfl hstab, Finset.sum_const, smul_eq_mul]
  have hspec := Nat.multinomial_spec Finset.univ c
  rw [hc] at hspec
  rw [Fintype.card_fin] at hcount
  refine Nat.eq_of_mul_eq_mul_left
    (Finset.prod_pos (s := Finset.univ) fun b _ => Nat.factorial_pos (c b)) ?_
  rw [hspec, hcount, mul_comm]

-- The binomial coefficient `(n + m).choose m` is a polynomial function of `n`.
private lemma exists_polynomial_eval_eq_choose (m : ℕ) :
    ∃ p : Polynomial ℚ, ∀ n : ℕ, p.eval (n : ℚ) = ((n + m).choose m : ℚ) := by
  refine ⟨Polynomial.C ((m.factorial : ℚ)⁻¹) * (ascPochhammer ℚ m).comp (Polynomial.X + 1),
    fun n => ?_⟩
  have h := ascPochhammer_nat_eq_natCast_ascFactorial ℚ (n + 1) m
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [show (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) by push_cast; ring, h]
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  push_cast
  field_simp

/-- **Block counts of an exchangeable decomposition.** Let $X_i$, for $i$ in a finite set $I$, be
binary variables, let $\mu$ be a measure on the assignments $x : I \to \{0, 1\}$, for instance
their law, and let $e : I \to \{1, \dots, k\} \times \{1, \dots, w\}$ decompose the variables into
$k$ blocks of $w$ variables, $e(i) = (j, r)$ meaning that $X_i$ is the $r$-th variable of block
$j$. Suppose that the decomposition is exchangeable for $\mu$: for every permutation $\pi$ of
$\{1, \dots, k\}$ and every assignment $x$, the assignment under which each block $j$ takes the
word that block $\pi(j)$ takes under $x$ has the same mass as $x$. Let
$T(x) = (c_b)_{b \in \{0,1\}^w}$ be the block counts of $x$, where $c_b$ is the number of blocks
$j$ whose word $(x(e^{-1}(j, 1)), \dots, x(e^{-1}(j, w)))$ is $b$. Then:

1. $\mu$ is partially exchangeable with respect to $T$: $T(x) = T(x')$ implies
   $\mu(\{x\}) = \mu(\{x'\})$;
2. the values of $T$ are exactly the weak compositions of $k$ into $2^w$ parts, the vectors
   $(c_b)_{b \in \{0,1\}^w}$ of natural numbers with $\sum_b c_b = k$, and there are
   $\binom{k + 2^w - 1}{2^w - 1}$ of them;
3. for fixed $w$, the number of values of $T$ is a polynomial function of $k$: there is a
   polynomial $p$ with rational coefficients such that $p(m) = \binom{m + 2^w - 1}{2^w - 1}$ for
   every natural number $m$;
4. for each such vector $(c_b)$, exactly $k! / \prod_b c_b!$ assignments $x$ have
   $T(x) = (c_b)$.

Source: [M. Niepert and G. Van den Broeck, *Tractability through Exchangeability: A New Perspective
on Efficient Probabilistic Inference* (Definitions 4 and 6, p. 4, and the proof of Theorem 4,
pp. 4–5)][niepert2014tractability], where the count in 4 is written as a product of binomial
coefficients; 3 is derived here. -/
theorem exchangeableDecomposition_blockCounts [Fintype ι] [DecidableEq ι] (μ : Measure (ι → Bool))
    (e : ι ≃ Fin k × Fin w) (h : IsExchangeableDecomposition μ e) :
    Function.FactorsThrough (fun x => μ {x}) (blockCounts e) ∧
      Set.range (blockCounts e) = {c | ∑ b, c b = k} ∧
      Nat.card (Set.range (blockCounts e)) = (k + 2 ^ w - 1).choose (2 ^ w - 1) ∧
      (∃ p : Polynomial ℚ, ∀ m : ℕ,
        p.eval (m : ℚ) = ((m + 2 ^ w - 1).choose (2 ^ w - 1) : ℚ)) ∧
      ∀ c : (Fin w → Bool) → ℕ, ∑ b, c b = k →
        (Finset.univ.filter fun x => blockCounts e x = c).card = Nat.multinomial Finset.univ c := by
  have hcomp : blockCounts e = (fun (g : Fin k → Fin w → Bool) (b : Fin w → Bool) =>
      (Finset.univ.filter fun j => g j = b).card) ∘ blockWords e := rfl
  have hrange : Set.range (blockCounts e) = {c | ∑ b, c b = k} := by
    rw [hcomp, (blockWords e).surjective.range_comp, range_fiberCard]
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  refine ⟨fun x y hxy => ?_, hrange, ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨p, hp⟩ := Fintype.exists_perm_of_fiber (blockWords e x) (blockWords e y) fun b => by
      rw [Fintype.card_subtype, Fintype.card_subtype]; exact congrFun hxy b
    have hx : x = fun i => y (e.symm (p (e i).1, (e i).2)) := by
      funext i
      have := congrFun (hp (e i).1) (e i).2
      rw [blockWords_apply, blockWords_apply, Prod.mk.eta, Equiv.symm_apply_apply] at this
      exact this.symm
    simp only
    rw [hx, h p y]
  · rw [hrange, show Nat.card ↑{c : (Fin w → Bool) → ℕ | ∑ b, c b = k} =
        Nat.card (Sym (Fin w → Bool) k) from
          Nat.card_congr (Sym.equivNatSumOfFintype (Fin w → Bool) k).symm,
      Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [show 2 ^ w + k - 1 = k + (2 ^ w - 1) by omega,
      show k + 2 ^ w - 1 = k + (2 ^ w - 1) by omega, Nat.choose_symm_add]
  · obtain ⟨p, hp⟩ := exists_polynomial_eval_eq_choose (2 ^ w - 1)
    exact ⟨p, fun m => by rw [hp, show m + 2 ^ w - 1 = m + (2 ^ w - 1) by omega]⟩
  · rw [← card_fiberCard_eq_multinomial c hc]
    exact Finset.card_equiv (blockWords e) fun x => by simp [hcomp]

end MathlibExt.Probability.FinitePartialExchangeability
