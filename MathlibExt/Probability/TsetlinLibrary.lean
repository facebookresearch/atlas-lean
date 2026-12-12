/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import MathlibExt.LinearAlgebra.Matrix.Charpoly.Newton
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# The spectrum of the Tsetlin library

Rows describe the current shelf order and columns the new order. A request moves the
named book to the front, without rearranging any of the others.
-/

noncomputable section
open Finset Matrix Polynomial
open scoped BigOperators
namespace ProbabilityTheory.Tsetlin
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Shelf orders.** A shelf on a finite set of books contains each of those books once,
in some order. Taking the full set gives the states of the move-to-front chain.

Source: C. A. Athanasiadis and P. Diaconis, *Functions of Random Walks on Hyperplane
Arrangements*, [Example 2.3](https://arxiv.org/pdf/0912.1686v3#page=7). -/
@[expose] public def Shelf (s : Finset α) := {l : List α // l.Perm s.toList}

public instance (s : Finset α) : Fintype (Shelf s) := Fintype.subtype s.toList.permutations.toFinset
  (fun _ ↦ by simp [List.mem_permutations])
public instance (s : Finset α) : DecidableEq (Shelf s) := inferInstanceAs (DecidableEq (Subtype _))

omit [Fintype α] in
private lemma card_shelf (s : Finset α) : Fintype.card (Shelf s) = s.card.factorial := by
  let : Fintype {l : List α // l.Perm s.toList} := (inferInstance : Fintype (Shelf s))
  rw [show Fintype.card (Shelf s) = s.toList.permutations.toFinset.card from
    Fintype.card_of_subtype _ (by simp [List.mem_permutations])]
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, length_toList]

private abbrev Deck (α : Type*) [Fintype α] := Shelf (univ : Finset α)
omit [Fintype α] [DecidableEq α] in
private lemma nd {s : Finset α} (d : Shelf s) : d.val.Nodup := d.property.nodup_iff.2 s.nodup_toList
omit [Fintype α] [DecidableEq α] in
private lemma mem {s : Finset α} (d : Shelf s) (a : α) : a ∈ d.val ↔ a ∈ s :=
  d.property.mem_iff.trans mem_toList
private def assemble (s : Finset α) (l : List α) (hn : l.Nodup)
    (hm : ∀ a, a ∈ l ↔ a ∈ s) : Shelf s :=
  ⟨l, (List.perm_ext_iff_of_nodup hn s.nodup_toList).2 (fun a ↦ (hm a).trans mem_toList.symm)⟩

private abbrev Word (α : Type*) := {l : List α // l.Nodup}
private def unseen (l : List α) (s : List α) := s.filter (fun x ↦ decide (x ∉ l))
omit [Fintype α] in
private lemma unseen_mem (l s : List α) (a : α) : a ∈ unseen l s ↔ a ∈ s ∧ a ∉ l := by simp [unseen]
private def promote (l : Word α) (d : Deck α) : Deck α :=
  assemble univ (l.val ++ unseen l.val d.val) (List.nodup_append.2
    ⟨l.property, (nd d).filter _, fun a ha b hb he ↦ (unseen_mem _ _ _ |>.1 hb).2 (he ▸ ha)⟩)
    (fun a ↦ by have hd := (mem d a).2 (mem_univ _); simp [unseen, hd]; tauto)
private def extend (l : Word α) (i : α) : Word α :=
  if h : i ∈ l.val then l else ⟨l.val ++ [i], by simp [List.nodup_append, l.property]; grind⟩
omit [Fintype α] in
private lemma mem_extend (l : Word α) (i a : α) : a ∈ (extend l i).val ↔ a ∈ l.val ∨ a = i := by
  unfold extend; split <;> simp_all
private abbrev single (i : α) : Word α := ⟨[i], by simp⟩
private abbrev emptyWord : Word α := ⟨[], by simp⟩
private lemma promote_single (l : Word α) (i : α) (d : Deck α) :
    promote l (promote (single i) d) = promote (extend l i) d := by
  apply Subtype.ext
  change l.val ++ unseen l.val ([i] ++ unseen [i] d.val) =
    (extend l i).val ++ unseen (extend l i).val d.val
  by_cases hi : i ∈ l.val
  · have same : (fun a : α ↦ !decide (a ∈ l.val) && !decide (a = i)) =
        fun x ↦ !decide (x ∈ l.val) := by
      funext x; by_cases hx : x = i <;> simp_all
    simp [extend, hi, unseen, List.filter_filter, same]
  · simp [extend, hi, unseen, List.filter_filter, List.append_assoc]

/-- **Move-to-front update.** Move the requested book to the front of the shelf; the relative
order of the remaining books is unchanged, including when the request is already first.

Source: Athanasiadis and Diaconis, [Example 2.3](https://arxiv.org/pdf/0912.1686v3#page=7). -/
public def move (i : α) (d : Shelf (univ : Finset α)) : Shelf (univ : Finset α) :=
  promote (single i) d

/-- **List after one request.** The requested label comes first, followed by the previous
list with that label filtered out, in its original order.

Source: Athanasiadis and Diaconis, [Example 2.3](https://arxiv.org/pdf/0912.1686v3#page=7). -/
public theorem move_val (i : α) (d : Shelf (univ : Finset α)) :
    (move i d).val = i :: d.val.filter (fun j ↦ decide (j ≠ i)) := by
  change [i] ++ unseen [i] d.val = _; simp [unseen]

section Trace
variable {K : Type*} [CommSemiring K]
private abbrev R (l : Word α) : Matrix (Deck α) (Deck α) K :=
  Matrix.of fun d e ↦ if promote l d = e then 1 else 0

/-- **Move-to-front matrix.** The entry from one shelf to another sums the weights of the
requests that produce that update. For nonnegative real weights of sum one it is a Markov
transition matrix. No normalization is built into the definition.

Source: Athanasiadis and Diaconis, [Example 2.3](https://arxiv.org/pdf/0912.1686v3#page=7),
for probability weights. Here the same weighted matrix is defined over a commutative semiring. -/
@[expose] public def transition (w : α → K) :
    Matrix (Shelf (univ : Finset α)) (Shelf (univ : Finset α)) K :=
  Matrix.of fun d e ↦ ∑ i, if move i d = e then w i else 0

-- Read a history from most recent to oldest. An older request for a book already in the sequence
-- has no effect; any other older request appends that book to the priority list.
private lemma advance (w : α → K) (l : Word α) :
    transition w * R l = ∑ i, w i • R (extend l i) := by
  ext d e
  simp only [Matrix.mul_apply, transition, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro i _
  rw [sum_eq_single (move i d)]
  · simp only [ite_true, move, promote_single]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

private def fix_equiv (l : Word α) :
    {d : Deck α // promote l d = d} ≃ Shelf (l.val.toFinsetᶜ) := by
  let tail (d : Deck α) : Shelf (l.val.toFinsetᶜ) :=
    assemble _ (unseen l.val d.val) ((nd d).filter _) (by
      intro x; have hd := (mem d x).2 (mem_univ _); simp [unseen, hd])
  let fill (t : Shelf (l.val.toFinsetᶜ)) : Deck α := assemble univ (l.val ++ t.val)
    (List.nodup_append.2 ⟨l.property, nd t, fun a ha b hb he ↦ by
      have ht : b ∉ l.val := by simpa only [mem_compl, List.mem_toFinset] using (mem t b).1 hb
      exact ht (he ▸ ha)⟩) (by
      intro a; simp [mem t]; tauto)
  have rem (t : Shelf (l.val.toFinsetᶜ)) : unseen l.val (fill t).val = t.val := by
    change unseen l.val (l.val ++ t.val) = _
    rw [unseen, List.filter_append, List.filter_eq_nil_iff.2 (fun a ha ↦ by simp [ha]),
      List.filter_eq_self.2 (fun a ha ↦ by simpa using (mem t a).1 ha), List.nil_append]
  exact ⟨fun p ↦ tail p.val, fun t ↦ ⟨fill t, Subtype.ext (by
    change l.val ++ unseen l.val (fill t).val = _; rw [rem]; rfl)⟩,
    fun p ↦ Subtype.ext p.property, fun t ↦ Subtype.ext (rem t)⟩

private lemma perm_count (l : Word α) : Fintype.card {σ : Equiv.Perm α // ∀ i ∈ l.val, σ i = i} =
    (l.val.toFinsetᶜ).card.factorial := by
  rw [← card_perms_of_finset]
  apply Fintype.card_of_subtype
  intro σ
  rw [mem_perms_of_finset_iff]
  simp only [Finset.mem_compl, List.mem_toFinset]
  exact ⟨fun h i hi => by_contra fun ne => h ne hi, fun h {_} ne hi => ne (h _ hi)⟩

private abbrev fixedBy (σ : Equiv.Perm α) (l : Word α) := ∀ i ∈ l.val, σ i = i
private abbrev mass (w : α → K) (σ : Equiv.Perm α) := ∑ i, if σ i = i then w i else 0
-- A priority list fixes exactly as many complete orders as there are permutations
-- fixing its labels: both counts are the factorial of the number of remaining labels.
private lemma trace_R (l : Word α) : (R l : Matrix _ _ K).trace =
    ∑ σ : Equiv.Perm α, if fixedBy σ l then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, R, Matrix.of_apply, Finset.sum_boole,
    ← Fintype.card_subtype]
  rw [Fintype.card_congr (fix_equiv l), card_shelf, perm_count]

private lemma trace_word (w : α → K) (k : ℕ) (l : Word α) :
    ((transition w) ^ k * R l).trace =
      ∑ σ : Equiv.Perm α, if fixedBy σ l then (mass w σ) ^ k else 0 := by
  induction k generalizing l with
  | zero => simpa using trace_R (K := K) l
  | succ k ih =>
    rw [pow_succ, mul_assoc, advance, Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, ih, smul_eq_mul, Finset.mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro σ _
    have test (i : α) : fixedBy σ (extend l i) ↔ fixedBy σ l ∧ σ i = i := by
      simp only [fixedBy, mem_extend]; grind
    by_cases h : fixedBy σ l
    · rw [ite_eq_left h]; simp_rw [test, pow_succ]
      rw [show mass w σ ^ k * mass w σ =
        ∑ i, mass w σ ^ k * (if σ i = i then w i else 0) from Finset.mul_sum ..]
      apply sum_congr rfl; intro i _; by_cases e : σ i = i
      · rw [ite_eq_left ⟨h, e⟩, ite_eq_left e]; ring
      · rw [ite_eq_right (fun H ↦ e H.2), ite_eq_right e]; ring
    · simp [test, h]

private lemma R_nil : R (emptyWord : Word α) = (1 : Matrix _ _ K) := by
  have e (d : Deck α) : promote emptyWord d = d := Subtype.ext (by simp [promote, assemble, unseen])
  ext i j; simp only [R, Matrix.of_apply, e, Matrix.one_apply]

/-- **Power traces of the Tsetlin library.** For each permutation of the book labels, add
the weights of its fixed labels. The trace after $k$ updates is the sum of the $k$th powers
of these numbers, with one summand per permutation even when some sums coincide.

Source: Athanasiadis and Diaconis, [Example 2.3, (2.8)](https://arxiv.org/pdf/0912.1686v3#page=7),
for the eigenvalue list at probability weights. This trace identity, including the zeroth power,
holds over any commutative semiring. -/
public theorem trace_pow_transition (w : α → K) (k : ℕ) :
    ((transition w) ^ k).trace = ∑ σ : Equiv.Perm α, (∑ i, if σ i = i then w i else 0) ^ k := by
  simpa only [R_nil, mul_one, fixedBy, emptyWord, List.not_mem_nil, false_implies,
    implies_true, ite_true] using
    trace_word w k emptyWord

end Trace

section Newton
variable {K : Type*} [Field K]

private lemma charpoly_eq_of_traces {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CharZero K] (A : Matrix I I K) (B : Matrix J J K)
    (d : Fintype.card I = Fintype.card J)
    (h : ∀ k : ℕ, (A ^ k).trace = (B ^ k).trace) : A.charpoly = B.charpoly := by
  have rev (i : ℕ) : A.charpolyRev.coeff i = B.charpolyRev.coeff i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero =>
        simp only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Polynomial.revAt_zero,
          Polynomial.coeff_natDegree]; exact A.charpoly_monic.trans B.charpoly_monic.symm
      | succ k =>
        apply mul_right_cancel₀ (show (k : K) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
        rw [Matrix.coeff_charpolyRev_succ_mul_eq_neg_sum,
          Matrix.coeff_charpolyRev_succ_mul_eq_neg_sum]
        congr 1; apply sum_congr rfl; intro u hu
        have sum : u.1 + u.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
        rw [ih u.1 (by omega), h]
  ext i
  have eq := rev (revAt (Fintype.card I) i)
  simpa only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
    ← d,
    Polynomial.revAt_invol] using eq

private lemma charpoly_field [CharZero K] (w : α → K) :
    (transition w).charpoly = ∏ σ : Equiv.Perm α, (X - C (∑ i, if σ i = i then w i else 0)) := by
  rw [← Matrix.charpoly_diagonal]; apply charpoly_eq_of_traces
  · rw [card_shelf, Fintype.card_perm, card_univ]
  · intro k; rw [trace_pow_transition, Matrix.diagonal_pow, Matrix.trace_diagonal]; rfl

end Newton

private abbrev characteristicProduct {A : Type*} [CommRing A] (w : α → A) : A[X] :=
  ∏ σ : Equiv.Perm α, (X - C (mass w σ))

private lemma map_transition {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (w : α → A) :
    ((transition w).map f).charpoly = (transition (f ∘ w)).charpoly := by
  congr 1; ext d e; simp [transition, map_sum, apply_ite f]

private lemma map_product {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (w : α → A) :
    Polynomial.map f (characteristicProduct w) = characteristicProduct (f ∘ w) := by
  unfold characteristicProduct; rw [Polynomial.map_prod]; apply prod_congr rfl; intro σ _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; congr 2
  simp [mass, apply_ite f]

/-- **Characteristic polynomial of the move-to-front chain.** With one factor for each
permutation $σ$ of the book labels, it is the product of $X-\sum_{σ(i)=i}w_i$. This counts
algebraic multiplicity, including for zero weights or repeated subset sums.

Sources:
- R. M. Phatarfod (1991), as stated by Brown and Diaconis, [§3C, Example 1, p. 15](https://pi.math.cornell.edu/~kbrown/papers/hyperplane_walk.pdf#page=15), for each subset weight with multiplicity the number of permutations having that exact fixed set.
- K. S. Brown, [*Semigroups, rings, and Markov chains*, §7.3, Theorem 4 and (17)](https://arxiv.org/pdf/math/0006145#page=22), for arbitrary field coefficients. This formulation over commutative rings also allows zero divisors. -/
public theorem charpoly_transition {A : Type*} [CommRing A] (w : α → A) :
    (transition w).charpoly = ∏ σ : Equiv.Perm α, (X - C (∑ i, if σ i = i then w i else 0)) := by
  let U := MvPolynomial α ℤ
  let x : α → U := MvPolynomial.X
  let ι := algebraMap U (FractionRing U)
  have e : (transition x).charpoly = characteristicProduct x := by
    apply Polynomial.map_injective ι (IsFractionRing.injective U (FractionRing U))
    rw [← Matrix.charpoly_map, map_transition, map_product]; exact charpoly_field _
  let f : U →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) w
  have fx : f ∘ x = w := funext fun i ↦ MvPolynomial.eval₂_X _ _ _
  have eq := congrArg (Polynomial.map f) e
  rw [← Matrix.charpoly_map, map_transition, map_product, fx] at eq; exact eq

/-- **Stochasticity of the Tsetlin transition.** When the requests have nonnegative real
weights summing to one, every entry is nonnegative and every row sums to one.

Source: Athanasiadis and Diaconis, [Example 2.3](https://arxiv.org/pdf/0912.1686v3#page=7). -/
public theorem transition_stochastic (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    transition w ∈ Matrix.rowStochastic ℝ (Shelf (univ : Finset α)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]; constructor
  · intro d e; unfold transition; simp only [Matrix.of_apply]; apply sum_nonneg
    intro i _; split_ifs <;> simp [hw]
  · intro d; simp only [transition, Matrix.of_apply]; rw [sum_comm]; simpa using hs

private abbrev bookset (l : Word α) := l.val.toFinset
private abbrev level (w : α → ℝ) (l : Word α) := ∑ i ∈ bookset l, w i
private abbrev levels (w : α → ℝ) := (univ : Finset (Finset α)).image (fun s ↦ ∑ i ∈ s, w i)
private abbrev above (w : α → ℝ) (l : Word α) := (levels w).filter fun r ↦ level w l ≤ r
private abbrev pol (s : Finset ℝ) : ℝ[X] := ∏ r ∈ s, (X - C r)

private lemma advance_new (w : α → ℝ) (l : Word α) :
    (transition w - level w l • 1) * R l =
      ∑ i ∈ univ with i ∉ bookset l, w i • R (extend l i) := by
  rw [sub_mul, smul_mul_assoc, one_mul, advance,
    ← sum_filter_add_sum_filter_not univ (fun i ↦ i ∈ bookset l) (fun i ↦ w i • R (extend l i))]
  have H : (∑ i ∈ univ with i ∈ bookset l, w i • (R (extend l i) : Matrix _ _ ℝ)) =
      level w l • R l := by
    rw [Finset.filter_mem_eq_inter, univ_inter, Finset.sum_smul]; apply sum_congr rfl; intro i hi
    simp [extend, show i ∈ l.val from List.mem_toFinset.1 hi]
  rw [H, add_sub_cancel_left]

-- A request of positive weight for a new book strictly raises the weight of the priority
-- list. Thus one linear factor per distinct weight level suffices, even when sums coincide.
private lemma kill (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (l : Word α) :
    aeval (transition w) (pol (above w l)) * R l = 0 := by
  classical
  generalize eq : Fintype.card α - (bookset l).card = k
  induction k using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    let s := above w l; let a := level w l
    have ha : a ∈ s := mem_filter.2 ⟨mem_image.2 ⟨bookset l, mem_univ _, rfl⟩, le_rfl⟩
    have split : pol s = pol (s.erase a) * (X - C a) := (prod_erase_mul s _ ha).symm
    change aeval (transition w) (pol s) * _ = _
    rw [split, map_mul, mul_assoc, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      advance_new, Matrix.mul_sum]
    apply sum_eq_zero; intro i hi; rw [Matrix.mul_smul]
    by_cases zi : w i = 0
    · simp [zi]
    have fresh := (mem_filter.1 hi).2
    have H : bookset (extend l i) = insert i (bookset l) := by
      ext x; simp [bookset, mem_extend, or_comm]
    have grow : a < level w (extend l i) := by
      change a < ∑ j ∈ bookset (extend l i), w j; rw [H, sum_insert fresh]; dsimp [a]
      linarith [(hw i).lt_of_ne (Ne.symm zi)]
    have sub : above w (extend l i) ⊆ s.erase a := by
      intro x hx; obtain ⟨hx, e⟩ := mem_filter.1 hx
      exact mem_erase.2 ⟨(grow.trans_le e).ne', mem_filter.2 ⟨hx, grow.le.trans e⟩⟩
    obtain ⟨f, hf⟩ := prod_dvd_prod_of_subset _ _ (fun r : ℝ ↦ X - C r) sub
    have dim : Fintype.card α - (bookset (extend l i)).card < k := by
      have hle := (bookset (extend l i)).card_le_univ
      rw [H, card_insert_of_notMem fresh] at hle ⊢; omega
    have zero := ih _ dim (extend l i) rfl
    change pol (s.erase a) = pol (above w (extend l i)) * f at hf
    rw [hf, mul_comm (pol _) f, map_mul, mul_assoc, zero, mul_zero, smul_zero]

private lemma eigenspan {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V)
    (s : Finset ℝ) :
    LinearMap.ker (aeval T (pol s)) ≤ ⨆ r : ℝ, T.eigenspace r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pol, Module.End.one_eq_id]
  | @insert r s hr ih =>
    have cop : IsCoprime (X - C r) (pol s) := IsCoprime.prod_right fun t ht ↦
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (ne_of_mem_of_not_mem ht hr).symm).isUnit
    rw [show pol (insert r s) = (X - C r) * pol s from prod_insert hr,
      ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime T cop]
    apply sup_le _ ih
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ← Module.End.eigenspace_def]
    exact le_iSup T.eigenspace r

/-- **Real diagonalizability of the Tsetlin library.** For nonnegative real request weights,
the real eigenspaces of the move-to-front transition matrix span the full space of real
functions on shelf orders. Zero weights and coincident subset sums are allowed.

Sources:
- Brown and Diaconis, [*Random walk and hyperplane arrangements*, Theorem 1, p. 3 and §3C, Example 1](https://pi.math.cornell.edu/~kbrown/papers/hyperplane_walk.pdf#page=3), for diagonalizability under nonnegative probability weights.
- Athanasiadis and Diaconis, [Example 2.3, (2.8)](https://arxiv.org/pdf/0912.1686v3#page=7), for the move-to-front instance. The weights here need not sum to one. -/
public theorem iSup_eigenspace_transition (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (⨆ r : ℝ, Module.End.eigenspace (Matrix.toLin' (transition w)) r) = ⊤ := by
  have h := kill w hw emptyWord; rw [R_nil, mul_one] at h
  have zero : aeval ((Matrix.toLinAlgEquiv') (transition w)) (pol (above w emptyWord)) = 0 := by
    rw [aeval_algHom_apply, h, map_zero]
  have E := eigenspan (Matrix.toLinAlgEquiv' (transition w)) (above w emptyWord)
  rw [zero, LinearMap.ker_zero] at E; exact top_unique E

private lemma roots_transition (w : α → ℝ) : (transition w).charpoly.roots =
    (univ : Finset (Equiv.Perm α)).val.map (mass w) := by
  rw [charpoly_transition, Polynomial.roots_prod _ _
    (prod_ne_zero_iff.2 fun i _ ↦ X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, mass]

/-- **Multiplicity at the stationary eigenvalue.** For probability request weights, if
exactly $z$ books are never requested, then the root $1$ of the characteristic polynomial
has multiplicity $z!$. In particular it is simple exactly when at most one book has zero
weight. Positive weights of equal size need not be distinguished.

Source: Brown and Diaconis, [§3C, Example 1, (3.1)](https://pi.math.cornell.edu/~kbrown/papers/hyperplane_walk.pdf#page=15), count permutations fixing every label in a specified subset. For the unit root this is the count fixing every positive-weight book. -/
public theorem multiplicity_one_transition (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    rootMultiplicity 1 (transition w).charpoly = (univ.filter fun i ↦ w i = 0).card.factorial := by
  classical
  let books := univ.filter fun i ↦ w i ≠ 0
  let l : Word α := ⟨books.toList, books.nodup_toList⟩
  have test (σ : Equiv.Perm α) : 1 = mass w σ ↔ fixedBy σ l := by
    have eq := sum_filter_add_sum_filter_not univ (fun i ↦ σ i = i) w
    rw [hs] at eq
    have e : mass w σ = ∑ i ∈ univ with σ i = i, w i := (sum_filter ..).symm
    rw [e]; constructor
    · intro h i hi
      have zero : ∑ j ∈ univ with ¬ σ j = j, w j = 0 := by linarith
      by_contra hn
      have wi := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hw j)).1 zero i
        (mem_filter.2 ⟨mem_univ _, hn⟩)
      simp [l, books, wi] at hi
    · intro h
      have zero : ∑ j ∈ univ with ¬ σ j = j, w j = 0 := by
        apply sum_eq_zero; intro j hj; by_contra hn
        exact (mem_filter.1 hj).2 (h j (by simp [l, books, hn]))
      linarith
  rw [← Polynomial.count_roots, roots_transition, Multiset.count_map]
  change (univ.filter fun σ : Equiv.Perm α ↦ 1 = mass w σ).card = _
  simp_rw [test]; rw [← Fintype.card_subtype, perm_count]
  congr 2; ext; simp [books, l]

/-- **Spectral gap of the Tsetlin library.** For nonnegative weights summing to one, let
$a,b$ be two distinct books of least combined weight among all pairs. After removing one
copy of $1$, the largest remaining eigenvalue is $1-w_a-w_b$. If two books have weight zero,
a second copy of $1$ remains, so the gap is zero.

Source: Athanasiadis and Diaconis, [Example 2.3, (2.8)](https://arxiv.org/pdf/0912.1686v3#page=7),
for the spectrum indexed by permutations. The extremum is derived here. -/
public theorem largest_remaining_root (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (a b : α) (hab : a ≠ b) (least : ∀ i j, i ≠ j → w a + w b ≤ w i + w j) :
    IsGreatest {x : ℝ | x ∈ ((transition w).charpoly.roots.erase 1)} (1 - (w a + w b)) := by
  classical
  have idmass : mass w (1 : Equiv.Perm α) = 1 := by simpa [mass] using hs
  have H (x : ℝ) : x ∈ (transition w).charpoly.roots.erase 1 ↔
      ∃ σ : Equiv.Perm α, σ ≠ 1 ∧ mass w σ = x := by
    rw [roots_transition, ← idmass, ← Multiset.map_erase_of_mem _ _
      (show (1 : Equiv.Perm α) ∈ (univ : Finset _).val by simp)]
    simp only [Multiset.mem_map, ← Finset.erase_val, Finset.mem_val, Finset.mem_erase,
      mem_univ, and_true]
  have total (σ : Equiv.Perm α) : mass w σ + ∑ i ∈ σ.support, w i = 1 := by
    rw [show mass w σ = ∑ i ∈ univ with σ i = i, w i from (sum_filter ..).symm]
    have eq : σ.support = univ.filter fun i ↦ ¬σ i = i := by ext; simp
    rw [eq, sum_filter_add_sum_filter_not, hs]
  constructor
  · apply (H _).2
    have ne : Equiv.swap a b ≠ 1 := fun e ↦ hab (by
      simpa [hab] using congrArg (fun σ : Equiv.Perm α ↦ σ b) e)
    refine ⟨Equiv.swap a b, ne, ?_⟩
    have h := total (Equiv.swap a b); rw [Equiv.Perm.support_swap hab] at h
    simp [hab] at h; linarith
  · intro x hx; obtain ⟨σ, hσ, rfl⟩ := (H x).1 hx
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hσ
    change σ i ≠ i at hi
    have ij : ({i, σ i} : Finset α) ⊆ σ.support := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Equiv.Perm.mem_support]
      exact ⟨hi, fun eq ↦ hi (σ.injective eq)⟩
    have le := sum_le_sum_of_subset_of_nonneg (f := w) ij (fun j _ _ ↦ hw j)
    simp [Ne.symm hi] at le; linarith [least i (σ i) hi.symm, total σ]

end ProbabilityTheory.Tsetlin
