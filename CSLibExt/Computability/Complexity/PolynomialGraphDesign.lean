/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigdersonDesign
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Polynomial graph designs and their intersection profile

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Lemma 7.22 and Construction 7.23, p. 234. Vadhan gives a general existence and deterministic
construction theorem for small-intersection designs. Here an explicit field-based family is
analyzed at its own parameters; its exact overlap counts are not attributed to the book. No
general construction runtime is claimed.
-/

namespace Cslib.PolynomialGraphDesign

open Polynomial Finset Module

variable {F : Type*} [Field F] [DecidableEq F] {ℓ a : ℕ}

private noncomputable def poly (c : Fin a → F) := (degreeLTEquiv F a).symm c

/-- **Graph of an evaluation word.** Given $ℓ$ evaluation nodes in a field and $a$ coefficients,
place point $(i,P(x_i))$ in the block for each index $i$, with $P$ the polynomial of degree
below $a$ having those coefficients. The zero vector gives the graph of the zero polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Lemma 7.22 and Construction 7.23, p. 234. The source gives a design existence result and
uses its blocks; polynomial graphs are the construction here. -/
public noncomputable def block (x : Fin ℓ → F) (c : Fin a → F) : Finset (Fin ℓ × F) :=
  univ.image fun i ↦ (i, (poly c).val.eval (x i))

/-- **Agreement indices.**
For two coefficient vectors of length $a$ over a field, collect the indices of the $ℓ$ nodes
where their polynomial evaluations coincide. No distinctness is needed to define this set; the
root bound uses distinct abscissas.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, pp. 234–235, uses intersections of design blocks; here their indices are realized as
polynomial agreements. -/
public noncomputable def hits (x : Fin ℓ → F) (c d : Fin a → F) :=
  univ.filter fun i ↦ (poly c).val.eval (x i) = (poly d).val.eval (x i)

private lemma block_card (x : Fin ℓ → F) (c : Fin a → F) : (block x c).card = ℓ := by
  rw [block, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), card_univ,
    Fintype.card_fin]

private lemma overlap (x : Fin ℓ → F) (c d : Fin a → F) :
    (block x c ∩ block x d).card = (hits x c d).card := by
  let p (i : Fin ℓ) := (i, (poly c).val.eval (x i))
  have h : block x c ∩ block x d = (hits x c d).image p := by
    ext ⟨i,y⟩; simp [block, hits, p, Prod.ext_iff]; aesop
  rw [h, card_image_of_injective _ (fun _ _ he ↦ congrArg Prod.fst he)]

private lemma distinct_hits (x : Fin ℓ → F) (hx : Function.Injective x) {c d : Fin a → F}
    (h : c ≠ d) : (hits x c d).card < a := by
  by_contra! hn
  have hd (v : Fin a → F) : (poly v).val.degree < (hits x c d).card :=
    (mem_degreeLT.mp (poly v).property).trans_le (by exact_mod_cast hn)
  exact h ((degreeLTEquiv F a).symm.injective (Subtype.ext
    (eq_of_degrees_lt_of_eval_index_eq _ hx.injOn (hd c) (hd d) (fun _ hi ↦ (mem_filter.mp hi).2))))

/-- **Graph blocks form a small-intersection design.** In a field of order $q$, use $ℓ$
distinct nodes and all degree-below-$a$ polynomials, with $a≤ℓ$. The $q^a$ blocks are
distinct, each has $ℓ$ points in a universe of size $ℓq$, and each distinct pair has overlap
at most $\max(0,a-1)$. Any enumerations of coefficient vectors and universe points give a
list satisfying the combinatorial design predicate in those coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Lemma 7.22 and Construction 7.23, p. 234. The lemma gives asymptotic existence and
construction bounds; these concrete parameters are proved here. For positive $a$, the overlap
bound $a-1$ is the strict bound $<a$ of Problem 3.2, p. 73. -/
public theorem design [Fintype F] (x : Fin ℓ → F) (hx : Function.Injective x) (ha : a ≤ ℓ)
    (v : Fin (Fintype.card F ^ a) ≃ (Fin a → F)) (u : (Fin ℓ × F) ≃ Fin (ℓ * Fintype.card F)) :
    let L := List.ofFn fun i ↦ (block x (v i)).map u.toEmbedding
    (univ.image (block x (a := a))).card = Fintype.card F ^ a ∧ L.length = Fintype.card F ^ a ∧
      NisanWigdersonDesign.IsDesign (ℓ * Fintype.card F) ℓ (a - 1) L := by
  have hi : Function.Injective (block x (a := a)) := by
    intro c d he; by_contra hn
    have h := overlap x c d
    rw [he, inter_self, block_card] at h
    have := distinct_hits x hx hn; omega
  refine ⟨by simp [card_image_of_injective _ hi], List.length_ofFn, ?_⟩
  constructor
  · intro i; simp [block_card]
  · intro i j hij
    simp only [List.get_ofFn, ← map_inter, card_map, overlap]
    apply Nat.le_sub_one_of_lt (distinct_hits x hx (v.injective.ne ?_))
    exact fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := Fintype.card F ^ a)) h))

/-- **Design existence at field-sized lengths.** If $a≤ℓ≤q$ for a field $F$ of order $q$,
its polynomial graphs give a list of $q^a$ blocks on $ℓq$ points satisfying the size-$ℓ$,
overlap-at-most-$\max(0,a-1)$ design condition. At $a=0$ the only block is the zero graph.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Lemma 7.22, p. 234, asserts designs in a different parameter regime. This field-sized
family does not assert that lemma's full tradeoff or runtime. -/
public theorem exists_design (F : Type*) [Field F] [Fintype F] (a ℓ : ℕ) (ha : a ≤ ℓ)
    (hℓ : ℓ ≤ Fintype.card F) : ∃ L : List (Finset (Fin (ℓ * Fintype.card F))),
      L.length = Fintype.card F ^ a ∧
      NisanWigdersonDesign.IsDesign (ℓ * Fintype.card F) ℓ (a - 1) L := by
  classical
  let x := (Fin.castLEEmb hℓ).trans (Fintype.equivFin F).symm.toEmbedding
  let v : Fin (Fintype.card F ^ a) ≃ (Fin a → F) := Fintype.equivOfCardEq (by simp)
  let u : (Fin ℓ × F) ≃ Fin (ℓ * Fintype.card F) := Fintype.equivOfCardEq (by simp)
  exact ⟨_, (design x x.injective ha v u).2⟩

private noncomputable def restrictMap (x : Fin ℓ → F) (T : Finset (Fin ℓ)) (a : ℕ) :
    (Fin a → F) →ₗ[F] (T → F) := LinearMap.pi fun i ↦
      ((leval (x i.val)).comp (degreeLT F a).subtype).comp (degreeLTEquiv F a).symm.toLinearMap

/-- **Agreement on prescribed nodes.** Over a field of order $q$, fix any coefficient vector
$c$ of length $a$, distinct evaluation nodes $x_i$, and a set $T$ of their indices. Exactly
$q^{\max(0,a-|T|)}$ vectors agree with $c$ throughout $T$. In particular once $|T|≥a$ only
$c$ remains, including when $c$ is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, pp. 234–235, uses pairwise overlaps of design blocks. This prescribed-subset count is an
interpolation calculation for the polynomial family here. -/
public theorem prescribed [Fintype F] (x : Fin ℓ → F) (hx : Function.Injective x)
    (c : Fin a → F) (T : Finset (Fin ℓ)) :
    (univ.filter fun d ↦ T ⊆ hits x c d).card = Fintype.card F ^ (a - T.card) := by
  classical
  let M := restrictMap x T a
  have hiff (d : Fin a → F) : T ⊆ hits x c d ↔ M d = M c := by
    constructor
    · intro h; exact funext fun i ↦ ((mem_filter.mp (h i.property)).2).symm
    · intro h i hi; exact mem_filter.mpr ⟨mem_univ _, (congrFun h ⟨i,hi⟩).symm⟩
  have hd : finrank F (Fin a → F) = a := finrank_fin_fun F
  have hr : finrank F M.range = min a T.card := by
    by_cases h : a ≤ T.card
    · rw [min_eq_left h]; apply (LinearMap.finrank_range_of_inj ?_).trans hd
      intro d e hd'
      apply (degreeLTEquiv F a).symm.injective; apply Subtype.ext
      exact eq_of_degrees_lt_of_eval_index_eq T hx.injOn
        ((mem_degreeLT.mp (poly d).property).trans_le (by exact_mod_cast h))
        ((mem_degreeLT.mp (poly e).property).trans_le (by exact_mod_cast h))
        (fun i hi ↦ congrFun hd' ⟨i,hi⟩)
    · rw [min_eq_right (by omega), show M.range = ⊤ from LinearMap.range_eq_top.mpr ?_]
      · simp [finrank_fintype_fun_eq_card]
      · intro y
        let z (i : T) := x i.val
        have hz := hx.comp (Subtype.val_injective (p := fun i ↦ i ∈ T))
        let p := Lagrange.interpolate univ z y
        have hp : p.degree < a := (Lagrange.degree_interpolate_lt y hz.injOn).trans_le (by
          simp only [card_univ, Fintype.card_coe]; exact_mod_cast le_of_not_ge h)
        exact ⟨degreeLTEquiv F a ⟨p,mem_degreeLT.mpr hp⟩, funext fun i ↦ by
          change (poly ((degreeLTEquiv F a) _)).val.eval _ = _
          simpa only [poly, LinearEquiv.symm_apply_apply] using
            Lagrange.eval_interpolate_at_node (v := z) y hz.injOn (mem_univ i)⟩
  have hk := M.finrank_range_add_finrank_ker
  rw [hd, hr] at hk
  let e : {d // T ⊆ hits x c d} ≃ M.ker := {
    toFun d := ⟨d.val - c, by rw [LinearMap.mem_ker, map_sub, (hiff _).mp d.property, sub_self]⟩
    invFun z := ⟨z.val + c, (hiff _).mpr (by
      rw [map_add, LinearMap.mem_ker.mp z.property, zero_add])⟩
    left_inv d := Subtype.ext (sub_add_cancel ..)
    right_inv z := Subtype.ext (add_sub_cancel_right ..) }
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    show finrank F M.ker = a - T.card by omega]

private lemma enumerator [Fintype F] (x : Fin ℓ → F) (hx : Function.Injective x)
    (c : Fin a → F) {R : Type*} [CommSemiring R] (z : R) :
    ∑ d : Fin a → F, (z + 1) ^ (block x c ∩ block x d).card =
      ∑ i ∈ range (ℓ+1), (ℓ.choose i : R) * (Fintype.card F : R) ^ (a-i) * z^i := by
  classical
  let U := (univ : Finset (Fin ℓ)).powerset
  have hrow (d : Fin a → F) : (z+1) ^ (hits x c d).card =
      ∑ T ∈ U, if T ⊆ hits x c d then z^T.card else 0 := by
    rw [← sum_filter]
    have hset : U.filter (fun T ↦ T ⊆ hits x c d) = (hits x c d).powerset := by ext; simp [U]
    rw [hset, sum_powerset_apply_card, add_pow]
    apply sum_congr rfl; intro j _; simp [nsmul_eq_mul, mul_comm]
  simp_rw [overlap, hrow]
  rw [sum_comm]
  have hcol (T : Finset (Fin ℓ)) :
      (∑ d : Fin a → F, if T ⊆ hits x c d then z^T.card else 0) =
        (Fintype.card F : R) ^ (a - T.card) * z^T.card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, prescribed x hx, Nat.cast_pow]
  simp_rw [hcol]
  dsimp only [U]
  rw [sum_powerset_apply_card (fun i ↦ (Fintype.card F : R) ^ (a-i) * z^i), card_univ,
    Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_assoc]

/-- **Binomial moments of the overlaps.** For all $q^a$ coefficient vectors over a field of
order $q$, fix any reference vector and $ℓ$ distinct nodes. Summing the number of $j$-subsets
in each intersection gives exactly ${ℓ\choose j}q^{\max(0,a-j)}$, for every natural $j$.
This includes the reference vector itself and counts messages if evaluations are not injective.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, pp. 234–235, uses the shared seed positions of two blocks. The exact moment formula is
obtained here from interpolation on prescribed positions. -/
public theorem binomial_moment [Fintype F] (x : Fin ℓ → F) (hx : Function.Injective x)
    (c : Fin a → F) (j : ℕ) :
    ∑ d : Fin a → F, (block x c ∩ block x d).card.choose j =
      ℓ.choose j * Fintype.card F ^ (a - j) := by
  classical
  have h := congrArg (fun p : ℕ[X] ↦ p.coeff j) (enumerator x hx c (X : ℕ[X]))
  simp only [finsetSum_coeff, coeff_X_add_one_pow, Nat.cast_id] at h
  rw [h]
  have he (i : ℕ) : ((ℓ.choose i : ℕ[X]) * (Fintype.card F : ℕ[X]) ^ (a-i) * X^i).coeff j =
      if j = i then ℓ.choose i * Fintype.card F ^ (a-i) else 0 := by
    rw [← coeff_C_mul_X_pow]; congr 2; simp
  simp only [he, sum_ite_eq, mem_range]
  split <;> rename_i hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : ℓ < j), zero_mul]

/-- **Exact intersection multiplicities about a fixed polynomial.** Over a field of size $q$,
evaluate all $q^a$ coefficient vectors on the $ℓ$ distinct nodes. For any fixed message,
including zero, the number of messages with overlap exactly $j$ is the signed sum below.
The exponent $a-i$ is truncated at zero: prescribing at least $a$ agreements leaves just
the reference message. The binomial factor vanishes for $i<j$, where $i-j$ also truncates.
The self-intersection at $j=ℓ$ is included. Messages need not encode distinctly if $a>ℓ$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Lemma 7.22 and Construction 7.23, p. 234, concern small pairwise intersections; the exact
distribution here follows by binomial inversion for this family. -/
public theorem distribution [Fintype F] (x : Fin ℓ → F) (hx : Function.Injective x)
    (c : Fin a → F) (j : ℕ) :
    ((univ.filter fun d : Fin a → F ↦ (block x c ∩ block x d).card = j).card : ℤ) =
      ∑ i ∈ range (ℓ+1), (ℓ.choose i : ℤ) * (Fintype.card F : ℤ) ^ (a-i) *
        ((-1 : ℤ) ^ (i-j) * i.choose j) := by
  classical
  have h := enumerator x hx c (X + C (-1 : ℤ))
  have hX : (X + C (-1 : ℤ)) + 1 = X := by rw [C_neg, C_1]; ring
  rw [hX] at h
  have h' := congrArg (fun p : ℤ[X] ↦ p.coeff j) h
  simp only [finsetSum_coeff, coeff_X_pow] at h'
  rw [← sum_boole]
  convert h' using 1
  · apply sum_congr rfl; intro d _; simp [eq_comm]
  · apply sum_congr rfl; intro i _
    have he : ((ℓ.choose i : ℤ[X]) * (Fintype.card F : ℤ[X]) ^ (a-i)) =
        C ((ℓ.choose i : ℤ) * (Fintype.card F : ℤ) ^ (a-i)) := by simp
    rw [he, coeff_C_mul, coeff_X_add_C_pow]

/-- **Exact lookup-table total and predecessor bound.** With distinct nodes in a field of
order $q$, assign a block intersecting the reference block in $j$ positions a full table of
$2^j$ entries. Summing these costs over every other message, then adding the self cost
$2^ℓ$, gives $\sum_{i=0}^ℓ {ℓ\choose i}q^{\max(0,a-i)}$. Consequently any predecessor set
which excludes the reference message costs at most that sum minus $2^ℓ$. This subtraction
is exact; this counts table entries rather than circuit gates or running time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Construction 7.23, p. 234 and proof of Theorem 7.24, p. 235, use tables on shared
positions. The finite sum and self-term correction are derived here. -/
public theorem advice [Fintype F] (x : Fin ℓ → F) (hx : Function.Injective x) (c : Fin a → F) :
    let cost (d : Fin a → F) := 2 ^ (block x c ∩ block x d).card
    let total := ∑ i ∈ range (ℓ+1), ℓ.choose i * Fintype.card F ^ (a-i)
    (∑ d ∈ univ.erase c, cost d) + 2^ℓ = total ∧
      ∀ P : Finset (Fin a → F), c ∉ P → (∑ d ∈ P, cost d) ≤ total - 2^ℓ := by
  intro cost total
  have he := enumerator x hx c (1 : ℕ)
  have hself : cost c = 2^ℓ := by simp [cost, block_card]
  have hfull : ∑ d, cost d = total := by simpa only [one_add_one_eq_two, Nat.cast_id,
    one_pow, mul_one, cost, total] using he
  have h := sum_erase_add univ cost (mem_univ c)
  rw [hself, hfull] at h
  refine ⟨h, fun P hc ↦ ?_⟩
  apply (sum_le_sum_of_subset_of_nonneg (t := univ.erase c) (s := P) ?_ (by simp)).trans_eq
    (show (∑ d ∈ univ.erase c, cost d) = total - 2^ℓ by omega)
  exact fun d hd ↦ mem_erase.mpr ⟨fun hh ↦ hc (hh ▸ hd), mem_univ d⟩

/-- **Total advice over a full ordering.** Use $ℓ$ distinct evaluation nodes over the
field of size $q$. Enumerate the $q^a$ messages without repetition. For each message count
$2^j$ table entries for each earlier block meeting it in $j$ points. Twice the total equals
$q^a$ times the full other-block sum in the preceding formula. The total does not depend on
the ordering, though the cost of an individual prefix can. Both subtractions truncate at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4, Construction 7.23, p. 234 and proof of Theorem 7.24, p. 235, use predecessor tables in the
NW argument. The exact all-pairs total here is specific to the polynomial blocks (counted by
message); no pseudorandomness or circuit-size claim is made. -/
public theorem ordered_advice [Fintype F] (x : Fin ℓ → F) (hx : Function.Injective x)
    (v : Fin (Fintype.card F ^ a) ≃ (Fin a → F)) :
    let cost (i j : Fin (Fintype.card F ^ a)) := 2 ^ (block x (v i) ∩ block x (v j)).card
    2 * (∑ i, ∑ j, if j < i then cost i j else 0) = Fintype.card F ^ a *
      ((∑ r ∈ range (ℓ+1), ℓ.choose r * Fintype.card F ^ (a-r)) - 2^ℓ) := by
  intro cost
  let T := ∑ r ∈ range (ℓ+1), ℓ.choose r * Fintype.card F ^ (a-r)
  have symm (i j) : cost i j = cost j i := by simp only [cost, inter_comm]
  have row (i) : (∑ j, ((if j < i then cost i j else 0) + (if i < j then cost i j else 0))) =
      T - 2 ^ ℓ := by
    have hi : ∑ j, cost i j = T := (v.sum_comp _).trans (by
      simpa only [T, one_add_one_eq_two, one_pow, mul_one, Nat.cast_id] using
        enumerator x hx (v i) (1 : ℕ))
    have hself : cost i i = 2^ℓ := by simp [cost, block_card]
    have heq := sum_erase_add univ (cost i) (mem_univ i)
    rw [hi, hself] at heq
    have h : ∑ j, ((if j < i then cost i j else 0) + (if i < j then cost i j else 0)) =
        ∑ j ∈ univ.erase i, cost i j := by
      rw [show univ.erase i = univ.filter (fun j ↦ j ≠ i) by ext; simp, sum_filter]
      apply sum_congr rfl; intro j _
      rcases lt_trichotomy j i with hj | rfl | hj
      · simp [hj, hj.ne, hj.not_gt]
      · simp
      · simp [hj, hj.ne', hj.not_gt]
    omega
  have hs : (∑ i, ∑ j, if j < i then cost i j else 0) =
      ∑ i, ∑ j, if i < j then cost i j else 0 := by
    rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [symm]
  conv_lhs => rw [two_mul]; rhs; rw [hs]
  rw [← sum_add_distrib]
  simp only [← sum_add_distrib, row, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, T]

end Cslib.PolynomialGraphDesign
