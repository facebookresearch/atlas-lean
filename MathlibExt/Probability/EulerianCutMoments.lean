/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Joint edge laws of a uniformly random cut

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Algorithm 2.39, p. 31; §3.4.2, Algorithm 3.16, p. 60. Vadhan uses a uniform random vertex
cut to approximate MaxCut on a graph without loops. The whole edge law, the algebraic generating
identities and the extension to labeled loops and parallel edges are derived here; they are not
claims of approximation strength.
-/

@[expose] public section
namespace ProbabilityTheory.EulerianCutMoments
open Finset
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Even endpoint incidence.** Count both endpoint occurrences of each selected edge label.
The set is even if every vertex count is even. A loop adds two to its vertex count; parallel
edges are separate labels. Orienting either end first makes no difference to this predicate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Algorithm 2.39, p. 31, samples a cut on a loopless graph. This incidence convention for
labeled edges is defined here. -/
def EvenSet (u v : E → V) (T : Finset E) : Prop := ∀ x,
  Even ((T.filter (fun e ↦ u e = x)).card + (T.filter (fun e ↦ v e = x)).card)

/-- **Parity of the two endpoint labels.** A Boolean vertex labeling cuts an edge exactly
when the two endpoint bits differ. The two global complementary labelings give the same cut.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, Algorithm 3.16, p. 60, uses independent vertex bits. This map records one bit per labeled
edge. -/
def cut (u v : E → V) (x : V → Bool) (e : E) := x (u e) ^^ x (v e)

private def sign (R : Type*) [CommRing R] (b : Bool) : R := if b then -1 else 1
private lemma sign_xor {R : Type*} [CommRing R] (a b : Bool) :
    sign R (a ^^ b) = sign R a * sign R b := by cases a <;> cases b <;> simp [sign]

omit [DecidableEq E] in
private lemma fold {R : Type*} [CommRing R] (T : Finset E) (u : E → V) (x : V → Bool) :
    (∏ e ∈ T, sign R (x (u e))) = ∏ i, sign R (x i) ^ (T.filter fun e ↦ u e = i).card := by
  rw [← T.prod_fiberwise u (fun e ↦ sign R (x (u e)))]; apply prod_congr rfl; intro i _
  rw [← prod_const]; apply prod_congr rfl; intro e he; rw [(mem_filter.mp he).2]

omit [DecidableEq E] in
/-- **All cut sign moments.** Take a finite vertex set and any finite set $T$ of edge labels.
Sum the product of the $\pm1$ cut signs over all vertex bit strings. It is $2^{|V|}$ if
all selected incidence counts are even, and zero otherwise. This sum identity works in any
commutative ring; probabilities use the usual real normalization. No connectedness, simplicity
or loop exclusion is necessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Algorithm 2.39, p. 31; §3.4, Algorithm 3.16, p. 60, choose uniform vertex bits. The
higher signed moments and even-incidence criterion are proved here. -/
theorem moment (R : Type*) [CommRing R] (u v : E → V) (T : Finset E) [Decidable (EvenSet u v T)] :
    (∑ x : V → Bool, ∏ e ∈ T, (if cut u v x e then (-1:R) else 1)) =
      if EvenSet u v T then 2 ^ Fintype.card V else 0 := by
  classical
  let d i := (T.filter fun e ↦ u e = i).card + (T.filter fun e ↦ v e = i).card
  have F (x : V → Bool) : (∏ e ∈ T, sign R (cut u v x e)) = ∏ i, sign R (x i)^d i := by
    simp only [cut,sign_xor,prod_mul_distrib,fold,d,pow_add]
  change (∑ x : V → Bool, ∏ e ∈ T, sign R (cut u v x e)) = _; simp_rw [F]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ sign R b ^ d i)]
  have eq (i : V) : (∑ b : Bool, sign R b ^ d i) = if Even (d i) then 2 else 0 := by
    rw [Fintype.sum_bool]; split_ifs with h
    · simp [sign,h.neg_one_pow]; ring
    · simp [sign,(Nat.not_even_iff_odd.mp h).neg_one_pow]
  simp_rw [eq]; rw [prod_ite_zero]; by_cases H : EvenSet u v T
  · simp [H,show ∀ i, Even (d i) from H]
  · simp [H,show ¬∀ i, Even (d i) from H]

/-- **Product expansion for edge observables.** For a finite vertex set, a finite labeled
edge set $S$, and coefficients in a commutative ring, weight each edge by $a_e+b_e$ if its
endpoints agree and $a_e-b_e$ otherwise. Summing the product over every vertex labeling kills
all terms except those choosing $b_e$ on an even-incidence subset. Thus this one multivariate
identity describes arbitrary simultaneous restrictions, not just the expected cut size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, Algorithm 3.16, p. 60, assigns each vertex its own coin. The even-subset expansion is
derived here from that sampling law. -/
theorem expansion {R : Type*} [CommRing R] (u v : E → V) (S : Finset E) (a b : E → R)
    [DecidablePred (EvenSet u v)] :
    (∑ x : V → Bool, ∏ e ∈ S, (b e * (if cut u v x e then -1 else 1) + a e)) =
      2 ^ Fintype.card V * ∑ T ∈ S.powerset.filter (EvenSet u v),
        (∏ e ∈ T, b e) * ∏ e ∈ S \ T, a e := by
  classical
  let z x e : R := if cut u v x e then -1 else 1
  change (∑ x : V → Bool, ∏ e ∈ S, (b e * z x e + a e)) = _
  simp_rw [prod_add,prod_mul_distrib]; rw [sum_comm,mul_sum,sum_filter]
  apply sum_congr rfl; intro T _
  let B := ∏ e ∈ T, b e; let A := ∏ e ∈ S \ T, a e
  change (∑ x : V → Bool, (B * (∏ e ∈ T, z x e)) * A) = _
  rw [← sum_mul,← mul_sum]; have H := moment R u v T
  change (∑ x : V → Bool, ∏ e ∈ T, z x e) = _ at H; rw [H]; split_ifs <;> ring

/-- **Exact probability generating identity for the cut size.** For a finite set of labeled
edges and a finite vertex set, color each vertex independently by a fair bit. For any element
$z$ of a commutative ring, $2^{|S|}$ times the sum of $z^{C(x)}$ over labelings equals the
even-subset polynomial below times $2^{|V|}$, where $C(x)$ counts the crossing edges. The
powers of two keep this an integer or polynomial identity without division.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Algorithm 2.39, p. 31, gives a randomized MaxCut approximation. The complete size
enumerator, with labeled loops or parallel edges allowed, is computed here. -/
theorem enumerator {R : Type*} [CommRing R] (u v : E → V) (S : Finset E) (z : R)
    [DecidablePred (EvenSet u v)] :
    (2:R)^S.card * (∑ x : V → Bool, z ^ (S.filter fun e ↦ cut u v x e).card) =
      2 ^ Fintype.card V * ∑ T ∈ S.powerset.filter (EvenSet u v),
        (1-z)^T.card * (1+z)^(S \ T).card := by
  have h := expansion u v S (fun _ ↦ 1+z) (fun _ ↦ 1-z)
  simp only [prod_const] at h; rw [← h,mul_sum]; apply sum_congr rfl; intro x _
  have eq (e : E) : (1-z)*(if cut u v x e then -1 else 1)+(1+z) =
      2*(if cut u v x e then z else 1) := by split_ifs <;> ring
  simp_rw [eq]; rw [prod_mul_distrib,prod_const,prod_ite]; simp


omit [DecidableEq E] in
/-- **Exact count of cuts matching prescribed edge bits.** On a finite vertex set and a
finite edge-label set $S$, prescribe crossing or noncrossing separately for every label in
$S$. Multiply the number of vertex strings realizing the prescription by $2^{|S|}$. The
result is $2^{|V|}$ times a signed sum over even-incidence subsets of $S$; its sign is
negative precisely when the subset contains an odd number of prescribed crossings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Algorithm 2.39, p. 31, uses a uniform random vertex subset. The joint edge-pattern count
here goes beyond its approximation guarantee. -/
theorem pattern (u v : E → V) (S : Finset E) (b : E → Bool) [DecidablePred (EvenSet u v)] :
    (2 : ℤ)^S.card * ((univ.filter fun x : V → Bool ↦ ∀ e ∈ S, cut u v x e = b e).card : ℤ) =
      2 ^ Fintype.card V * ∑ T ∈ S.powerset.filter (EvenSet u v),
        (-1 : ℤ)^(T.filter fun e ↦ b e).card := by
  classical
  have h := expansion u v S (fun _ ↦ (1:ℤ)) (fun e ↦ sign ℤ (b e))
  have H (x : V → Bool) (e : E) : sign ℤ (b e) * (if cut u v x e then -1 else 1) + 1 =
      if cut u v x e = b e then 2 else 0 := by cases b e <;> cases cut u v x e <;> norm_num [sign]
  have B (T : Finset E) : (∏ e ∈ T, sign ℤ (b e)) = (-1 : ℤ)^(T.filter fun e ↦ b e).card := by
    simp [sign,prod_ite]
  simp_rw [H,prod_ite_zero,prod_const,B] at h
  simpa [sum_boole, sum_ite, mul_comm] using h

omit [DecidableEq E] [Fintype V] in
private lemma parity [Finite V] {u v : E → V} {T : Finset E} (H : EvenSet u v T) (x : V → Bool) :
    (∏ e ∈ T, sign ℤ (cut u v x e)) = 1 := by
  let _ := Fintype.ofFinite V
  simp only [cut,sign_xor,prod_mul_distrib,fold]
  rw [← prod_mul_distrib]; simp only [← pow_add]
  apply prod_eq_one; intro i _; cases hx : x i <;> simp [sign,(H i).neg_one_pow]

omit [DecidableEq E] in
/-- **Realizable patterns and their common multiplicity.** For finite vertices and edge set
$S$, a pattern $b$ of crossing bits is realizable exactly when the number of prescribed
crossings in each even-incidence subset is even. Each realizable pattern has the same number
of vertex labelings. After multiplication by $2^{|S|}$ that common count is $2^{|V|}$ times
the number of even-incidence subsets of $S$. This includes isolated vertices and empty $S$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, Algorithm 3.16, p. 60, describes the vertex-bit construction. The parity tests and common
multiplicity for partially specified cuts are proved here. -/
theorem realize (u v : E → V) (S : Finset E) (b : E → Bool) [DecidablePred (EvenSet u v)] :
    let ok := ∀ T ⊆ S, EvenSet u v T → Even (T.filter fun e ↦ b e).card
    let c := (univ.filter fun x : V → Bool ↦ ∀ e ∈ S, cut u v x e = b e).card
    (0 < c ↔ ok) ∧
      (ok → 2^S.card * c = 2^Fintype.card V * (S.powerset.filter (EvenSet u v)).card) := by
  classical
  intro ok c
  have empty : EvenSet u v ∅ := by intro i; simp
  have pos : 0 < (S.powerset.filter (EvenSet u v)).card := card_pos.mpr ⟨∅,by simp [empty]⟩
  have count (good : ok) :
      2^S.card * c = 2^Fintype.card V * (S.powerset.filter (EvenSet u v)).card := by
    have h := pattern u v S b
    have ones : (∑ T ∈ S.powerset.filter (EvenSet u v), (-1:ℤ)^(T.filter fun e ↦ b e).card) =
        ((S.powerset.filter (EvenSet u v)).card : ℤ) := by
      rw [← nsmul_one]; apply sum_eq_card_nsmul; intro T ht; have m := mem_filter.mp ht
      exact (good T (mem_powerset.mp m.1) m.2).neg_one_pow
    rw [ones] at h; exact_mod_cast h
  refine ⟨⟨?_,fun h ↦ Nat.pos_of_ne_zero (fun he ↦ by
    have z := count h; rw [he,mul_zero] at z
    have hp : 0 < 2^Fintype.card V * (S.powerset.filter (EvenSet u v)).card := by positivity
    omega)⟩,count⟩
  intro hc T hT ev; obtain ⟨x,hx⟩ := card_pos.mp hc
  have h := parity ev x; have hh := (mem_filter.mp hx).2
  have e : (∏ i ∈ T, sign ℤ (cut u v x i)) = ∏ i ∈ T, sign ℤ (b i) :=
    prod_congr rfl fun i hi ↦ congrArg (sign ℤ) (hh i (hT hi))
  rw [e] at h; by_contra! odd; have eq := odd.neg_one_pow (α := ℤ)
  simp [sign,prod_ite,eq] at h

omit [DecidableEq E] in
/-- **Exactly when edge indicators are jointly fair and independent.** For a finite vertex
set and a fixed finite edge set $S$, every one of the $2^{|S|}$ prescribed edge patterns
has probability $2^{-|S|}$ under independent fair vertex bits if and only if $S$ contains
no nonempty even-incidence subset. Equivalently, this tests every choice of up to $k$ labels
for $k$-wise independence without any assumption of simplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, Algorithm 3.16, p. 60, uses uniform vertex bits. The characterization of uniform joint edge
patterns is proved here, not asserted by the algorithm. -/
theorem independent_iff (u v : E → V) (S : Finset E) :
    (∀ b : E → Bool, 2^S.card * (univ.filter fun x : V → Bool ↦ ∀ e ∈ S, cut u v x e = b e).card =
      2^Fintype.card V) ↔ ∀ T ⊆ S, EvenSet u v T → T = ∅ := by
  classical
  let C := S.powerset.filter (EvenSet u v)
  have empty : EvenSet u v ∅ := by intro i; simp
  have H : ∅ ∈ C := by simp [C,empty]
  constructor
  · intro fair T sub even; have h := (realize u v S (fun _ ↦ false)).2 (by simp)
    rw [fair] at h; change 2^Fintype.card V = 2^Fintype.card V * C.card at h
    have one : C.card = 1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^Fintype.card V)
      (by simpa using h.symm)
    obtain ⟨K,hK⟩ := card_eq_one.mp one
    have e : K = ∅ := by have h0 : (∅ : Finset E) = K := mem_singleton.mp (hK ▸ H); exact h0.symm
    have hT : T ∈ C := mem_filter.mpr ⟨mem_powerset.mpr sub,even⟩
    simpa [hK,e] using hT
  · intro simple b
    have hC : C = {∅} := by
      ext T; constructor
      · intro ht; have h := mem_filter.mp ht; simpa using simple T (mem_powerset.mp h.1) h.2
      · intro ht; obtain rfl : T = ∅ := mem_singleton.mp ht; exact H
    have good (T : Finset E) (sub : T ⊆ S) (even : EvenSet u v T) :
        Even (T.filter fun e ↦ b e).card := by
      rw [simple T sub even]; simp
    have h := (realize u v S b).2 good
    change _ = 2^Fintype.card V * C.card at h; simpa [hC] using h


omit [DecidableEq E] in
/-- **First order at which fair edge bits can fail.** For a finite vertex set, a finite
labeled edge set $S$, and an integer $k$, every selection of at most $k$ edges has the iid
fair-bit pattern law exactly when $S$ has no nonempty even-incidence subset of size at most
$k$. In particular, a single loop obstructs one-wise fairness and a repeated nonloop edge
obstructs two-wise independence when both labels are present.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.2, Algorithm 3.16, p. 60, draws independent vertex labels. This criterion concerns
independence of the induced edge labels, not independence of the vertices. -/
theorem order (u v : E → V) (S : Finset E) (k : ℕ) :
    (∀ U ⊆ S, U.card ≤ k → ∀ b : E → Bool,
        2 ^ U.card * (univ.filter fun x : V → Bool ↦ ∀ e ∈ U, cut u v x e = b e).card =
          2 ^ Fintype.card V) ↔ ∀ T ⊆ S, T.card ≤ k → T.Nonempty → ¬ EvenSet u v T := by
  constructor
  · intro law T sub size nonempty even
    have h := ((independent_iff u v T).mp (law T sub size)) T (Subset.rfl) even
    exact nonempty.ne_empty h
  · intro h U sub size; apply (independent_iff u v U).mpr
    intro T hT even; by_contra! ne
    exact h T (hT.trans sub) ((card_le_card hT).trans size) ne even

omit [DecidableEq E] in
/-- **Binomial cut size before the first parity obstruction.** If $S$ is a finite labeled
edge set containing no nonempty even-incidence subset, then the complete cut-size generating
polynomial, averaged over uniform vertex labelings, equals the one for $|S|$ independent
fair bits. The displayed cross-multiplied identity also works over rings of characteristic
two, though only its usual real specialization has a probability interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Algorithm 2.39, p. 31, samples a graph cut. This exact generating identity for
obstruction-free edge sets is obtained here. -/
theorem binomial {R : Type*} [CommRing R] (u v : E → V) (S : Finset E)
    (free : ∀ T ⊆ S, EvenSet u v T → T = ∅) (z : R) :
    (2:R)^S.card * (∑ x : V → Bool, z ^ (S.filter fun e ↦ cut u v x e).card) =
      2 ^ Fintype.card V * (1+z)^S.card := by
  classical
  have C : S.powerset.filter (EvenSet u v) = {∅} := by
    ext T; simp only [mem_filter,mem_powerset,mem_singleton]; constructor
    · intro h; exact free _ h.1 h.2
    · rintro rfl; refine ⟨empty_subset _,fun x ↦ ?_⟩; simp
  rw [enumerator u v S z,C]; simp

end ProbabilityTheory.EulerianCutMoments
