/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime-power generators from the Adem relations

Here multiplication means composition, with the right factor acting first. We impose the
power–power Adem relations, not any Bockstein relations. At two these are the relations
in the presentation by squares; at odd primes the results apply to the powers in any
algebra satisfying the relations, in particular in the presence of a Bockstein.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §4.L, printed pp. 496–498: the Adem relations, Proposition 4L.8,
  and the algebraic degree obstructions used in Theorem 4L.9.
-/

public noncomputable section
open Finset Function
namespace SteenrodPower
variable (p : ℕ) [Fact p.Prime]

/-- **Coefficient of a power–power Adem term.** For a prime $p$, $0<a<pb$ and
$0\le j\le\lfloor a/p\rfloor$, the coefficient of $Q^{a+b-j}Q^j$ in the Adem expansion
of $Q^aQ^b$ is $(-1)^{a+j}\binom{(p-1)(b-j)-1}{a-pj}$ in $\mathbb F_p$. Outside these bounds
the formula uses natural subtraction; it does not assert additional relations.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.L, p. 496, the square and reduced-power formulas. -/
@[expose] def coeff (a b j : ℕ) : ZMod p :=
  (-1) ^ (a + j) * (((p - 1) * (b - j) - 1).choose (a - p * j) : ℕ)

variable {A : Type*} [Ring A] [Algebra (ZMod p) A]

/-- **The power–power Adem relations.** In a unital associative algebra over $\mathbb F_p$,
write $Q^0=1$. For $0<a<pb$, require
$$Q^a Q^b=\sum_{j=0}^{\lfloor a/p\rfloor}(-1)^{a+j}
\binom{(p-1)(b-j)-1}{a-pj}Q^{a+b-j}Q^j.$$
At $p=2$ the $Q^i$ are squares in the classical application; at odd primes they are
reduced powers. No relation involving a Bockstein is part of this condition.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.L, p. 496. The condition here is on an abstract algebra family. -/
@[expose] def HasAdemRelations (Q : ℕ → A) : Prop := Q 0 = 1 ∧ ∀ a b, 0 < a → a < p * b →
  Q a * Q b = ∑ j ∈ range (a / p + 1), coeff p a b j • (Q (a + b - j) * Q j)

private lemma digit (n a : ℕ) : (n.choose a : ZMod p) =
    ((n % p).choose (a % p) : ZMod p) * ((n / p).choose (a / p) : ZMod p) := by
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat

private lemma small_choose {n a : ℕ} (hn : n < p) (ha : a ≤ n) : (n.choose a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
    ((Fact.out : p.Prime).coprime_choose_of_lt hn ha)

private lemma last_digit {n : ℕ} (hn : 0 < n) :
    (p * n - 1) % p = p - 1 ∧ (p * n - 1) / p = n - 1 := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : p * (d + 1) - 1 = p - 1 + p * d := by rw [Nat.mul_succ]; omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt (by omega)]; simp

-- The lower k digits are all p-1, while the leading digit can be any c-1 < p.
private lemma lower_full (c k a : ℕ) (hc : 0 < c) (hc' : c ≤ p) (ha : a < c * p ^ k) :
    ((c * p ^ k - 1).choose a : ZMod p) ≠ 0 := by
  have hp := (Fact.out : p.Prime).pos
  induction k generalizing a with
  | zero => simp only [pow_zero, mul_one] at *; exact small_choose p (by omega) (by omega)
  | succ k ih =>
    have hk : 0 < c * p ^ k := by positivity
    have e : c * p ^ (k + 1) = p * (c * p ^ k) := by ring
    rw [e, digit p, (last_digit p hk).1, (last_digit p hk).2]
    exact mul_ne_zero (small_choose p (by omega) (by have := Nat.mod_lt a hp; omega))
      (ih _ ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ, Nat.mul_assoc] using ha)))

/-- **An invertible leading Adem coefficient at a non-power index.** Let $i>0$ be not a
power of the prime $p$, let $b$ be the largest power of $p$ at most $i$, and put $a=i-b$.
Then $0<a<pb$ and the coefficient of $Q^i Q^0$ in the expansion of $Q^aQ^b$ is nonzero
in $\mathbb F_p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition 4L.8, p. 497. -/
theorem leading_ne_zero {i : ℕ} (hi : 0 < i) (hn : ∀ k, i ≠ p ^ k) :
    let b := p ^ (Nat.log p i)
    let a := i - b
    0 < a ∧ a < p * b ∧ coeff p a b 0 ≠ 0 := by
  let b := p ^ (Nat.log p i)
  have hp := (Fact.out : p.Prime).one_lt
  have hbi : b ≤ i := Nat.pow_log_le_self _ hi.ne'
  have hlt : i < p * b := by
    simpa [b, pow_succ', Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self hp i
  have hpos : 0 < b := by dsimp [b]; positivity
  have hneq : i ≠ b := hn _
  have hb : (p - 1) * b = p * b - b := by rw [Nat.sub_mul, one_mul]
  refine ⟨by change 0 < i - b; omega, by change i - b < p * b; omega, ?_⟩
  change coeff p (i - b) b 0 ≠ 0
  simp only [coeff, add_zero, Nat.sub_zero, mul_zero]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (lower_full p (p - 1) (Nat.log p i) (i - b) (by omega) (by omega) (by
      change i - b < (p - 1) * b; omega))

private theorem choose_vanish (k a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a + b = p ^ k) :
    (((p - 1) * b - 1).choose a : ZMod p) = 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  have pp := (Fact.out : p.Prime).pos
  induction k generalizing a b with
  | zero => simp only [pow_zero] at h; omega
  | succ k ih =>
    have hs : p ∣ a + b := by rw [h, pow_succ']; exact dvd_mul_right _ _
    by_cases hd : p ∣ a
    · have hd' : p ∣ b := (Nat.dvd_add_right hd).mp hs
      obtain ⟨x, rfl⟩ := hd; obtain ⟨y, rfl⟩ := hd'
      have hy : 0 < y := Nat.pos_of_mul_pos_left hb
      have hx : 0 < x := Nat.pos_of_mul_pos_left ha
      have hh : x + y = p ^ k := Nat.eq_of_mul_eq_mul_left pp (by rw [Nat.mul_add, h, pow_succ'])
      have hy' : 0 < (p - 1) * y := Nat.mul_pos (by omega) hy
      rw [show (p - 1) * (p * y) = p * ((p - 1) * y) by ring, digit p, (last_digit p hy').2,
        Nat.mul_div_cancel_left _ pp,
        ih _ _ hx hy hh, mul_zero]
    · let N := (p - 1) * b - 1
      have eq : N + 1 + b = p * b := by
        have pos := Nat.mul_pos (show 0 < p - 1 by omega) hb
        have hd := Nat.le_mul_of_pos_left b pp
        dsimp [N]; rw [Nat.sub_add_cancel (by omega), Nat.sub_mul, one_mul]; omega
      have e : (N + 1) % p = a % p := by
        apply (ZMod.natCast_eq_natCast_iff' ..).mp
        have e₁ : ((N + 1 + b : ℕ) : ZMod p) = 0 := by rw [eq]; simp
        have e₂ : ((a + b : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hs
        push_cast at e₁ e₂ ⊢; exact add_right_cancel (e₁.trans e₂.symm)
      have hlt : N % p + 1 < p := by
        have lt := Nat.mod_lt N pp
        by_contra! he
        have eq' : N % p + 1 = p := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt hp, eq', Nat.mod_self] at e
        exact hd (Nat.dvd_of_mod_eq_zero e.symm)
      rw [Nat.add_mod, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hlt] at e
      change (N.choose a : ZMod p) = 0
      rw [digit p, Nat.choose_eq_zero_of_lt (by omega : N % p < a % p)]; simp

/-- **Prime-power indices admit no nonzero separating leading coefficient.** If
$a,b>0$ and $a+b=p^k$, the coefficient $(-1)^a\binom{(p-1)b-1}{a}$ vanishes modulo $p$.
So when also $a<pb$, the term $Q^{a+b}Q^0$ of the relation for $Q^aQ^b$ has coefficient zero.

Source: This binomial criterion is derived here from the power–power relation in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, pp. 496–497, Proposition 4L.8 and the discussion following it. -/
theorem leading_zero {k a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = p ^ k) :
    coeff p a b 0 = 0 := by
  simp [coeff, choose_vanish p k a b ha hb h]

/-- **Eliminating an operation of non-prime-power index.** Suppose a family $Q^i$ in a
unital associative $\mathbb F_p$-algebra satisfies the power–power Adem relations and
$Q^0=1$. For a positive index $i$ not a power of $p$, put $b=p^{\lfloor\log_p i\rfloor}$
and $a=i-b$. Write $c_j=(-1)^{a+j}\binom{(p-1)(b-j)-1}{a-pj}$. Then $Q^i$ is
$c_0^{-1}$ times $Q^aQ^b-\sum_{1\le j\le\lfloor a/p\rfloor}c_jQ^{i-j}Q^j$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4L.8 and proof, p. 497. The solved formula here
specifies its coefficients for any algebra satisfying the stated relations. -/
theorem elimination (Q : ℕ → A) (hQ : HasAdemRelations p Q) {i : ℕ} (hi : 0 < i)
    (hn : ∀ k, i ≠ p ^ k) : let b := p ^ (Nat.log p i); let a := i - b
    Q i = (coeff p a b 0)⁻¹ • (Q a * Q b - ∑ j ∈ range (a / p),
      coeff p a b (j + 1) • (Q (i - (j + 1)) * Q (j + 1))) := by
  let b := p ^ (Nat.log p i); let a := i - b
  obtain ⟨ha, hab, hnz⟩ := leading_ne_zero p hi hn
  have sum : a + b = i := Nat.sub_add_cancel (Nat.pow_log_le_self p hi.ne')
  have rel := hQ.2 a b ha hab
  rw [Finset.sum_range_succ', sum, Nat.sub_zero, hQ.1, mul_one] at rel
  change Q i = (coeff p a b 0)⁻¹ • _
  rw [rel, add_sub_cancel_left, inv_smul_smul₀ hnz]

/-- **Generation by prime-power indices.** In a unital associative algebra over
$\mathbb F_p$, suppose $Q^0=1$ and the $Q^i$ satisfy the power–power Adem relations.
The subalgebra generated by all $Q^i$ is already generated by $Q^{p^k}$ for $k\ge0$.
This concerns the power operations; at odd primes it does not discard the Bockstein.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4L.8 and the generation statement on p. 497.
The subalgebra equality is stated here for any family obeying those relations. -/
theorem adjoin_primePowers (Q : ℕ → A) (hQ : HasAdemRelations p Q) :
    Algebra.adjoin (ZMod p) (Set.range (fun k : ℕ ↦ Q (p ^ k))) =
      Algebra.adjoin (ZMod p) (Set.range Q) := by
  let S := Algebra.adjoin (ZMod p) (Set.range (fun k : ℕ ↦ Q (p ^ k)))
  apply le_antisymm (Algebra.adjoin_mono (by rintro _ ⟨k, rfl⟩; exact Set.mem_range_self _))
  apply Algebra.adjoin_le; rintro _ ⟨i, rfl⟩; change Q i ∈ S
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hz : i = 0
    · rw [hz, hQ.1]; exact S.one_mem
    by_cases e : ∃ k, i = p ^ k
    · obtain ⟨k, rfl⟩ := e; exact Algebra.subset_adjoin (Set.mem_range_self k)
    push Not at e
    let b := p ^ (Nat.log p i); let a := i - b
    have hb : 0 < b := pow_pos (Fact.out : p.Prime).pos _
    obtain ⟨ha, hab, _⟩ := leading_ne_zero p (Nat.pos_of_ne_zero hz) e
    change 0 < a at ha; change a < p * b at hab
    have eq : a + b = i := Nat.sub_add_cancel (Nat.pow_log_le_self p hz)
    rw [elimination p Q hQ (Nat.pos_of_ne_zero hz) e]
    apply S.smul_mem; apply S.sub_mem (S.mul_mem (ih a (by omega)) (ih b (by omega)))
    apply S.sum_mem; intro j hj; apply S.smul_mem; apply S.mul_mem
    · exact ih _ (by have := Finset.mem_range.mp hj; omega)
    · have hdiv := (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
        (show a < b * p by simpa [Nat.mul_comm] using hab)
      have hj' : j < a / p := Finset.mem_range.mp hj; exact ih _ (by omega)

/-- **Keeping the Bockstein when reducing to prime-power generators.** Suppose a family
$Q^i$ in a unital associative $\mathbb F_p$-algebra has $Q^0=1$ and satisfies the
power–power Adem relations. After adjoining any additional element $\beta$, the
subalgebra generated by $\beta$ and all $Q^i$ equals the one generated by $\beta$ and
the $Q^{p^k}$. No relation on the additional element is needed for this equality.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition (the online edition's date could not be verified), p. 497, the remark
before Proposition 4L.8 (not read; unverified): the proposition implies that $\mathcal A_p$
($p$ odd) is generated by $\beta$ and the $P^{p^k}$, and the argument uses no property of
$\beta$. -/
theorem adjoin_with_extra (Q : ℕ → A) (hQ : HasAdemRelations p Q) (β : A) :
    Algebra.adjoin (ZMod p) (insert β (Set.range (fun k : ℕ ↦ Q (p ^ k)))) =
      Algebra.adjoin (ZMod p) (insert β (Set.range Q)) := by
  simp only [Set.insert_eq, Algebra.adjoin_union, adjoin_primePowers p Q hQ]

-- The defining relations between words of the free associative algebra, including index zero.
inductive Relation (p : ℕ) [Fact p.Prime] : FreeAlgebra (ZMod p) ℕ → FreeAlgebra (ZMod p) ℕ → Prop
  | unit : Relation p (FreeAlgebra.ι _ 0) 1
  | adem (a b : ℕ) (ha : 0 < a) (hab : a < p * b) :
      Relation p (FreeAlgebra.ι _ a * FreeAlgebra.ι _ b)
      (∑ j ∈ range (a / p + 1), coeff p a b j • (FreeAlgebra.ι _ (a + b - j) * FreeAlgebra.ι _ j))

/-- **The algebra presented by the power–power Adem relations.** Over $\mathbb F_p$, take
noncommuting generators $Q^i$ for $i\ge0$, impose $Q^0=1$ and the power–power Adem
relations, and take the quotient algebra. For $p=2$ this is the squares presentation.
For odd $p$ this definition includes no Bockstein generator or mixed relations.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.L, pp. 496–497, for the squares presentation and the
power–power part of the odd-prime relations. The isolated powers presentation is used here. -/
abbrev PowerAlgebra (p : ℕ) [Fact p.Prime] := RingQuot (Relation p)

-- The named generator in the presented algebra.
def op (i : ℕ) : PowerAlgebra p := RingQuot.mkAlgHom (ZMod p) _ (FreeAlgebra.ι _ i)

theorem op_relations : HasAdemRelations p (op p) := by
  refine ⟨?_, fun a b ha hab ↦ ?_⟩
  · simpa only [op, map_one] using RingQuot.mkAlgHom_rel (ZMod p) (Relation.unit (p := p))
  · simpa only [op, map_mul, map_sum, map_smul] using
      RingQuot.mkAlgHom_rel (ZMod p) (Relation.adem a b ha hab (p := p))

/-- **Evaluating Adem words in a family of operations.** Given elements $Q^i$ of a unital
associative $\mathbb F_p$-algebra with $Q^0=1$ satisfying the power–power Adem relations,
this is the algebra homomorphism from the powers presentation sending the generator with
index $i$ to $Q^i$. No commutativity of the target multiplication is needed.

Source: This evaluation is derived here from the presentation in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.L, pp. 496–497, retaining only the power–power part at odd primes. -/
def evaluate (Q : ℕ → A) (hQ : HasAdemRelations p Q) : PowerAlgebra p →ₐ[ZMod p] A :=
  RingQuot.liftAlgHom (ZMod p) ⟨FreeAlgebra.lift (ZMod p) Q, by
    intro x y h; cases h with
    | unit => simpa using hQ.1
    | adem a b ha hab =>
      simpa only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply] using hQ.2 a b ha hab⟩

@[simp] theorem evaluate_op (Q : ℕ → A) (hQ : HasAdemRelations p Q) (i : ℕ) :
    evaluate p Q hQ (op p i) = Q i := by simp [evaluate, op]

/-- **The evaluation is the only such homomorphism.** Given elements $Q^i$ of a unital
associative $\mathbb F_p$-algebra with $Q^0=1$ satisfying the power–power Adem relations,
every algebra homomorphism from the powers presentation sending the generator with index $i$
to $Q^i$ for every $i$ equals `evaluate`.

Source: This uniqueness is derived here from the defining property of the presentation. -/
theorem evaluate_unique (Q : ℕ → A) (hQ : HasAdemRelations p Q)
    (F : PowerAlgebra p →ₐ[ZMod p] A) (hF : ∀ i, F (op p i) = Q i) : F = evaluate p Q hQ := by
  apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext i
  exact (hF i).trans (evaluate_op p Q hQ i).symm

private lemma adjoin_all : Algebra.adjoin (ZMod p) (Set.range (op p)) = ⊤ := by
  apply top_unique; intro y hy; clear hy
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod p) (Relation p) y
  let S := Algebra.adjoin (ZMod p) (Set.range (op p))
  induction x using FreeAlgebra.induction with
  | grade0 r => exact (RingQuot.mkAlgHom (ZMod p) (Relation p)).commutes r ▸ S.algebraMap_mem r
  | grade1 i => exact Algebra.subset_adjoin (Set.mem_range_self i)
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | mul x y hx hy => rw [map_mul]; exact S.mul_mem hx hy

-- Dual numbers distinguish a chosen generator from every positive-degree product.
private def probe (k i : ℕ) : DualNumber (ZMod p) :=
  if i = 0 then 1 else if i = p ^ k then DualNumber.eps else 0
private lemma probe_product (k : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    probe p k a * probe p k b = 0 := by
  simp only [probe, ite_eq_right ha.ne', ite_eq_right hb.ne']; split <;> split <;> simp
private lemma probe_relations (k : ℕ) : HasAdemRelations p (probe p k) := by
  refine ⟨by simp [probe], ?_⟩; intro a b ha hab
  have hb : 0 < b := by
    by_contra! h; have eq : b = 0 := by omega
    simp [eq] at hab
  rw [probe_product p k ha hb, sum_range_succ']; symm
  apply (Eq.trans · (zero_add (0 : DualNumber (ZMod p))))
  congr 1
  · apply sum_eq_zero; intro j hj
    have hj' : j < a / p := mem_range.mp hj
    have hdiv := (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
      (by simpa [Nat.mul_comm] using hab : a < b * p)
    rw [probe_product p k (by omega) (by omega), smul_zero]
  · simp only [Nat.sub_zero, probe, ite_true, mul_one]; by_cases h : a + b = p ^ k
    · rw [leading_zero p ha hb h, zero_smul]
    · simp [ha.ne', h]

/-- **A square-zero detector for a prime-power operation.** For every $k\ge0$ there is
an algebra map from the powers presentation to $\mathbb F_p[\epsilon]/(\epsilon^2)$.
It sends $Q^{p^k}$ to $\epsilon$, all other positive-index generators to zero, and
$Q^0$ to one. This is a map out of the formal presentation, not an assertion about
operations on the cohomology of a particular space.

Source: This detector is derived here for the indecomposability discussed after
Proposition 4L.8 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, p. 497. Hatcher uses projective-space classes there. -/
def detect (k : ℕ) : PowerAlgebra p →ₐ[ZMod p] DualNumber (ZMod p) :=
  evaluate p (probe p k) (probe_relations p k)

theorem detect_op (k i : ℕ) : detect p k (op p i) =
    if i = 0 then 1 else if i = p ^ k then DualNumber.eps else 0 := evaluate_op ..

/-- **Which index sets generate the powers presentation.** A set $S$ of indices
supplies algebra generators $Q^i$ for the whole powers presentation over $\mathbb F_p$
if and only if $S$ contains every $p^k$ for $k\ge0$. At odd primes the algebra in this
criterion has the powers as its only generators; it is not the full algebra with
Bockstein. The index zero need not belong to $S$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4L.8 and the prime-power indecomposability
observation, p. 497. The exact index-set criterion for the powers presentation is derived here. -/
theorem adjoin_eq_top_iff (S : Set ℕ) :
    Algebra.adjoin (ZMod p) (op p '' S) = ⊤ ↔ ∀ k, p ^ k ∈ S := by
  constructor
  · intro h k; by_contra hn
    let D := detect p k
    have le : Algebra.adjoin (ZMod p) (op p '' S) ≤ (⊥ : Subalgebra (ZMod p) _).comap D := by
      apply Algebra.adjoin_le; rintro _ ⟨i, hi, rfl⟩
      change detect p k (op p i) ∈ (⊥ : Subalgebra (ZMod p) _)
      rw [detect_op]; split
      · exact one_mem _
      · rw [ite_eq_right (by rintro rfl; exact hn hi)]; exact zero_mem _
    have hx := le (show op p (p ^ k) ∈ Algebra.adjoin (ZMod p) (op p '' S) by rw [h]; trivial)
    change detect p k (op p (p ^ k)) ∈ (⊥ : Subalgebra (ZMod p) _) at hx
    rw [detect_op, ite_eq_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
      ite_eq_left rfl, Algebra.mem_bot] at hx
    obtain ⟨r, hr⟩ := hx
    have eq := congrArg TrivSqZeroExt.snd hr; exact zero_ne_one (α := ZMod p) eq
  · intro h; apply top_unique; rw [← adjoin_all p, ← adjoin_primePowers p (op p) (op_relations p)]
    apply Algebra.adjoin_mono; rintro _ ⟨k, rfl⟩; exact ⟨_, h k, rfl⟩

/-- **A nonzero power operation detects a nonzero prime-power operation.** Suppose the
$Q^i$ are endomorphisms of an $\mathbb F_p$-module satisfying the power–power Adem
relations with $Q^0=1$. If $i>0$ and $Q^i(x)\ne0$, some $Q^{p^k}(x)$ is nonzero with
$p^k\le i$.

Source: This bounded detection criterion is derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Proposition 4L.8, p. 497, as used in Theorem 4L.9, pp. 497–498. -/
theorem detects_primePower {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (Q : ℕ → Module.End (ZMod p) M) (hQ : HasAdemRelations p Q) (x : M) (i : ℕ)
    (hi : 0 < i) (hx : Q i x ≠ 0) : ∃ k, p ^ k ≤ i ∧ Q (p ^ k) x ≠ 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases lower : ∃ j, 0 < j ∧ j < i ∧ Q j x ≠ 0
    · obtain ⟨j, hj, hji, hj'⟩ := lower; obtain ⟨k, hk, H⟩ := ih j hji hj hj'
      exact ⟨k, hk.trans hji.le, H⟩
    by_cases e : ∃ k, i = p ^ k
    · obtain ⟨k, rfl⟩ := e; exact ⟨k, le_rfl, hx⟩
    push Not at e
    exfalso; apply hx
    let b := p ^ (Nat.log p i); let a := i - b
    have hb : 0 < b := pow_pos (Fact.out : p.Prime).pos _
    have hb' : b < i := lt_of_le_of_ne (Nat.pow_log_le_self p hi.ne') (Ne.symm (e _))
    have hab : a < p * b := (leading_ne_zero p hi e).2.1
    have hd : a / p < b := (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
      (by simpa [mul_comm] using hab)
    have hz {j} (hj : 0 < j) (hj' : j < i) : Q j x = 0 := by
      by_contra h; exact lower ⟨j, hj, hj', h⟩
    rw [elimination p Q hQ hi e]; change (coeff p a b 0)⁻¹ • ((Q a (Q b x)) - _) = 0
    rw [hz hb hb', map_zero]; suffices H : (∑ j ∈ range (a / p), coeff p a b (j + 1) •
      (Q (i - (j + 1)) * Q (j + 1))) x = 0 by rw [H]; simp
    rw [LinearMap.sum_apply]; apply sum_eq_zero; intro j hj
    change coeff p a b (j + 1) • Q (i - (j + 1)) (Q (j + 1) x) = 0
    rw [hz (by omega) (by have := mem_range.mp hj; omega), map_zero, smul_zero]

/-- **A nonzero top square across a degree gap has power-of-two index.** Suppose linear
endomorphisms $Q^j$ over $\mathbb F_2$ satisfy the square Adem relations and $Q^0=1$.
If $Q^n(x)\ne0$ for $n>0$ while $Q^j(x)=0$ for $0<j<n$, then $n$ is a power of two.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition (the online edition's date could not be verified), proof of
Theorem 4L.9, p. 497 (not read; unverified): for $p=2$, if $n$ is not a power of $2$ then
$\mathrm{Sq}^n$ vanishes on $\alpha$, because each composition $\mathrm{Sq}^{n-j}\mathrm{Sq}^j$
with $0<j<n$ passes through a zero group. -/
theorem square_degree_bound {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (Q : ℕ → Module.End (ZMod 2) M) (hQ : HasAdemRelations 2 Q) (x : M) {n : ℕ}
    (hn : 0 < n) (htop : Q n x ≠ 0) (hgap : ∀ j, 0 < j → j < n → Q j x = 0) :
    ∃ k : ℕ, n = 2 ^ k := by
  obtain ⟨k, hk, h⟩ := detects_primePower 2 Q hQ x n hn htop
  exact ⟨k, hk.eq_of_not_lt (fun e ↦ h (hgap _ (by positivity) e)) |>.symm⟩

/-- **An even-degree obstruction for a nonzero top power.** Let $m>0$, $p$ be a prime,
$x$ an element of an $\mathbb F_p$-module, and $Q^j$ linear endomorphisms satisfying
the power–power Adem relations with $Q^0=1$. Assume $Q^m(x)\ne0$ and $Q^j(x)=0$ whenever
$m$ does not divide $(p-1)j$. Then $2m=p^k\ell$ for an even divisor $\ell$ of $2(p-1)$. The
vanishing hypothesis is the degree gap when the target is supported in multiples of
$2m$ and $Q^j$ raises degree by $2(p-1)j$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition (the online edition's date could not be verified), proof of
Theorem 4L.9, odd-prime paragraph, p. 498 (not read; unverified): some $P^{p^i}$ is nonzero
and the target is concentrated in multiples of $n$, so $n$ divides $2p^i(p-1)$ and
$n=p^k\ell$ with $\ell$ an even divisor of $2(p-1)$. -/
theorem even_degree_bound {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (Q : ℕ → Module.End (ZMod p) M) (hQ : HasAdemRelations p Q) (x : M) {m : ℕ}
    (hm : 0 < m) (htop : Q m x ≠ 0) (hgap : ∀ j, ¬m ∣ (p - 1) * j → Q j x = 0) :
    ∃ k l : ℕ, Even l ∧ l ∣ 2 * (p - 1) ∧ 2 * m = p ^ k * l := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, _, hj⟩ := detects_primePower p Q hQ x m hm htop
  have hd : m ∣ (p - 1) * p ^ j := by by_contra h; exact hj (hgap _ h)
  obtain ⟨k, d, hnd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have cop := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right j
  rw [he] at hd
  have dd : d ∣ p - 1 := cop.dvd_of_dvd_mul_right ((dvd_of_mul_left_dvd hd) : d ∣ (p - 1) * p ^ j)
  refine ⟨k, 2 * d, even_two.mul_right _, Nat.mul_dvd_mul_left 2 dd, ?_⟩; rw [he]; ring

/-- **Exactly the non-prime-power operations are quadratic in smaller powers.** In the
power–power Adem presentation at a prime $p$, and for $i>0$, the generator $Q^i$ lies
in the $\mathbb F_p$-linear span of $Q^{i-j}Q^j$ with $0<j<i$ exactly when $i$ is not
a power of $p$. At two this is a statement about the algebra presented by the squares;
at odd primes the algebra here has no Bockstein generator.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4L.8 and the subsequent discussion of
indecomposability, p. 497. The square-zero test in the isolated presentation is derived here. -/
theorem quadratic_iff {i : ℕ} (hi : 0 < i) :
    op p i ∈ Submodule.span (ZMod p) (Set.range (fun j : {j : ℕ // 0 < j ∧ j < i} ↦
      op p (i - j.val) * op p j.val)) ↔ ∀ k, i ≠ p ^ k := by
  let S := Submodule.span (ZMod p) (Set.range (fun j : {j : ℕ // 0 < j ∧ j < i} ↦
    op p (i - j.val) * op p j.val))
  constructor
  · intro mem k e; let D := detect p k
    have le : S ≤ LinearMap.ker D.toLinearMap := by
      apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩
      change detect p k (_ * _) = 0; rw [map_mul, detect_op, detect_op]
      exact probe_product p k (Nat.sub_pos_of_lt j.2.2) j.2.1
    have z : detect p k (op p i) = 0 := le mem
    rw [detect_op, ite_eq_right hi.ne', ite_eq_left e] at z
    exact one_ne_zero (α := ZMod p) (congrArg TrivSqZeroExt.snd z)
  · intro hn; let b := p ^ (Nat.log p i); let a := i - b
    obtain ⟨ha, hab, _⟩ := leading_ne_zero p hi hn
    change 0 < a at ha; change a < p * b at hab
    have hb : 0 < b := pow_pos (Fact.out : p.Prime).pos _
    have sum : a + b = i := Nat.sub_add_cancel (Nat.pow_log_le_self p hi.ne')
    have hd : a / p < b := (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
      (by simpa [mul_comm] using hab)
    have term (j : ℕ) (hj : 0 < j) (hji : j < i) : op p (i - j) * op p j ∈ S :=
      Submodule.subset_span ⟨⟨j, hj, hji⟩, rfl⟩
    change op p i ∈ S; rw [elimination p (op p) (op_relations p) hi hn]; apply S.smul_mem
    apply S.sub_mem (term b hb (by omega)); apply S.sum_mem; intro j hj; apply S.smul_mem
    have hj' : j < a / p := mem_range.mp hj; exact term _ (by omega) (by omega)

end SteenrodPower
