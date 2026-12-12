/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Fixed-coordinate uniformity and adaptive observations of finite tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31 and Proposition 3.33, p. 72. The textbook defines the joint law at fixed
distinct positions and obtains it from polynomial evaluation. The pathwise equivalence for
adaptive procedures and sharp query-budget separation are derived here.
-/

open Finset Fintype

namespace MathlibExt.Probability.AdaptiveIndependentTables

/-- **Adaptive query tree.** A leaf returns a label in $B$. An internal node names an input
in $I$ and selects its next subtree using the answer in $A$. Paths may stop at different depths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, fixes the distinct inputs in advance. The tree formalism here
allows each query to depend on earlier answers. -/
public inductive Tree (I A B : Type*) where
  | leaf (b : B)
  | ask (i : I) (next : A → Tree I A B)

variable {I A B : Type*}

/-- **Run against one fixed table.** Return the ordered list of queried input/answer pairs
and the leaf label. Repeated queries read the same table entry, not fresh randomness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, samples a function once. This execution records the entire
adaptive observation of such a table. -/
@[expose] public def run : Tree I A B → (I → A) → List (I × A) × B
  | .leaf b, _ => ([], b)
  | .ask i next, f => let r := run (next (f i)) f; ((i, f i) :: r.1, r.2)

private def Fits (f : I → A) (l : List (I × A)) := ∀ e ∈ l, f e.1 = e.2

private theorem actual (t : Tree I A B) (f : I → A) : Fits f (run t f).1 := by
  induction t with
  | leaf => simp [Fits, run]
  | ask i next ih => simpa [Fits, run] using ih (f i)

private theorem replay (t : Tree I A B) (f g : I → A) (h : Fits g (run t f).1) :
    run t g = run t f := by
  induction t with
  | leaf => rfl
  | ask i next ih =>
    have eqn : g i = f i := h (i, f i) (by simp [run])
    have ht : Fits g (run (next (f i)) f).1 := fun e he ↦ h e (List.mem_cons_of_mem _ he)
    simp only [run, eqn, ih _ ht]

variable [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

/-- **Probability of a table event.** Given rational weights $p$ on functions from the
finite input set $I$ to the finite alphabet $A$, sum the weights of exactly those functions
satisfying the event. A probability law is represented by nonnegative weights of total one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, samples a finite function family. Here its induced distribution
on tables is represented by finite atom masses. -/
@[expose] public noncomputable def mass (p : (I → A) → ℚ) (P : (I → A) → Prop) : ℚ := by
  classical exact ∑ f ∈ univ.filter P, p f

/-- **Truly uniform table law.** Give each of the $|A|^{|I|}$ functions the same mass;
the nonempty answer alphabet permits even the empty input set, with its single table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, requires uniform joint values at distinct fixed inputs. The
uniform law on all tables serves as the comparator here. -/
@[expose] public def uniform (I A : Type*) [Fintype I] [Fintype A] (_ : I → A) : ℚ :=
  1 / (Fintype.card A : ℚ) ^ Fintype.card I

/-- **Uniform marginals through order $k$.** A finite table law has nonnegative rational
weights and gives every prescribed restriction to a set of at most $k$ inputs mass
$|A|^{-|S|}$. The empty restriction enforces normalization. Repeated labels in a sampled
family are represented by combining their probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, gives fixed-coordinate independence. Here all smaller orders,
including zero, are explicit so early stopping requires no padding. -/
public def KWise (k : ℕ) (p : (I → A) → ℚ) : Prop := (∀ f, 0 ≤ p f) ∧
  ∀ (S : Finset I), S.card ≤ k → ∀ u : I → A,
    mass p (fun f ↦ ∀ i ∈ S, f i = u i) = 1 / (Fintype.card A : ℚ) ^ S.card

/-- **All-table sampling has every fixed-coordinate marginal.** Any prescription on $s$
distinct indices of a finite table leaves $|A|^{|I|-s}$ completions. Thus the uniform table
law satisfies the marginal definition for every natural budget $k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, prescribes fixed-coordinate laws. Here the comparator's
probabilities follow by counting completions of a partial assignment. -/
public theorem uniform_wise (k : ℕ) : @KWise I A _ _ _ k (uniform I A) := by
  classical
  refine ⟨fun _ ↦ by unfold uniform; positivity, fun S _ u ↦ ?_⟩
  let T := univ.filter fun f : I → A ↦ ∀ i ∈ S, f i = u i
  have eqn : T = piFinset (fun i ↦ if i ∈ S then {u i} else univ) := by
    ext f; simp only [T, mem_filter, mem_univ, true_and, mem_piFinset]; constructor
    · intro h i; by_cases hi : i ∈ S <;> simp_all
    · intro h i hi; simpa [hi] using h i
  have hc : T.card = (Fintype.card A) ^ (Fintype.card I - S.card) := by
    rw [eqn, card_piFinset]; simp only [apply_ite Finset.card, card_singleton, card_univ, prod_ite]
    have he : (univ.filter fun i ↦ i ∉ S) = Sᶜ := by ext; simp
    simp [he, Finset.card_compl]
  unfold mass uniform
  have hT : (@Finset.filter _ (fun f : I → A ↦ ∀ i ∈ S, f i = u i)
      (fun _ ↦ Classical.propDecidable _) univ) = T := by ext; simp [T]
  rw [sum_const, nsmul_eq_mul, hT, hc, Nat.cast_pow]
  have hd := Nat.sub_add_cancel (card_le_univ S)
  nth_rw 2 [← hd]; rw [pow_add]; field_simp

private def seen (l : List (I × A)) := (l.map Prod.fst).toFinset

omit [Nonempty A] in
open scoped Classical in
/-- **Exact probability of an adaptive transcript.** Fix a deterministic tree, a table law
uniform through order $k$, and a proposed query/answer list $l$ and return value $b$. If $l$
mentions at most $k$ distinct inputs, its joint probability with $b$ is $|A|^{-s}$ for
$s$ distinct inputs when realizable, and zero otherwise. Realizability requires both a legal
completed path and consistent answers to repeated queries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, gives a fixed-input law for polynomials. The adaptive transcript
law here follows by replay for any such table distribution. -/
public theorem transcript {k : ℕ} {p : (I → A) → ℚ} (hp : KWise k p) (t : Tree I A B)
    (l : List (I × A)) (b : B) (hl : (l.map Prod.fst).toFinset.card ≤ k) :
    mass p (fun f ↦ run t f = (l, b)) = if ∃ f, run t f = (l, b) then
      1 / (Fintype.card A : ℚ) ^ (l.map Prod.fst).toFinset.card else 0 := by
  classical
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    have e (f : I → A) : run t f = (l, b) ↔ ∀ i ∈ seen l, f i = u i := by
      have H : Fits u l := by simpa only [hu] using actual t u
      constructor
      · intro hf i hi
        obtain ⟨⟨a, v⟩, hav, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        have Hf : Fits f l := by simpa only [hf] using actual t f
        exact (Hf _ hav).trans (H _ hav).symm
      · intro hr; rw [← hu]; apply replay
        rw [hu]; intro e he
        exact (hr e.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))).trans (H _ he)
    rw [show (fun f ↦ run t f = (l, b)) = (fun f ↦ ∀ i ∈ seen l, f i = u i) from
      funext fun f ↦ propext (e f)]
    exact hp.2 (seen l) hl u
  · have hh (f : I → A) : run t f ≠ (l, b) := fun e ↦ h ⟨f, e⟩
    simp [mass, hh]

omit [Nonempty A] in
private theorem mass_sum (p : (I → A) → ℚ) (P : (I → A) → Prop) [DecidablePred P] :
    mass p P = ∑ f, if P f then p f else 0 := by
  classical unfold mass; rw [sum_filter]; apply Finset.sum_congr rfl; intro f _; split_ifs <;> rfl

/-- **Exactly $k$ fixed inputs suffice.** If $k≤|I|$, nonnegative rational masses on finite
tables with the prescribed uniform law at every set of exactly $k$ coordinates already have
all smaller uniform marginals. Extend the queried set, then sum over its extra answer slots.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, specifies $k$ distinct inputs. The padding and marginalization
here justify applying that formulation to a shorter path. -/
public theorem of_exact {k : ℕ} (hk : k ≤ Fintype.card I) {p : (I → A) → ℚ} (hn : ∀ f, 0 ≤ p f)
    (hp : ∀ (T : Finset I), T.card = k → ∀ v : I → A,
      mass p (fun f ↦ ∀ i ∈ T, f i = v i) = 1 / (Fintype.card A : ℚ) ^ k) : KWise k p := by
  classical
  refine ⟨hn, fun S hs u ↦ ?_⟩
  obtain ⟨T, hST, _, hT⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simpa using hk)
  let V := univ.filter fun a : T → A ↦ ∀ i (hi : i ∈ S), a ⟨i, hST hi⟩ = u i
  let r (f : I → A) : T → A := fun i ↦ f i
  have split (w : (I → A) → ℚ) : mass w (fun f ↦ ∀ i ∈ S, f i = u i) =
      ∑ a ∈ V, mass w (fun f ↦ r f = a) := by
    simp_rw [mass_sum, ← sum_filter]; rw [sum_fiberwise_eq_sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl); ext f; simp [V, r]
  apply Eq.trans _ ((uniform_wise k).2 S hs u); rw [split, split]; apply Finset.sum_congr rfl
  intro a _; let v (i : I) := if hi : i ∈ T then a ⟨i, hi⟩ else u i
  have eqn : (fun f ↦ r f = a) = (fun f ↦ ∀ i ∈ T, f i = v i) := by
    funext f; apply propext; rw [funext_iff]; simp +contextual [r, v]
  rw [eqn, hp T hT, (uniform_wise k).2 T hT.le, hT]

/-- **Adaptive observation law.** On every realizable path the tree reads at most $k$
distinct inputs from its finite table; it may repeat a query arbitrarily or stop early. For
any event of the complete log and leaf label, its mass is the same as for a truly uniform
table. In particular the label alone has the same distribution, with no finite-label assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31 and Proposition 3.33, p. 72, concern fixed distinct inputs. Here summing
exact transcript masses gives the adaptive observation conclusion. -/
public theorem observation {k : ℕ} {p : (I → A) → ℚ} (hp : KWise k p) (t : Tree I A B)
    (budget : ∀ f, ((run t f).1.map Prod.fst).toFinset.card ≤ k) (E : List (I × A) × B → Prop) :
    mass p (fun f ↦ E (run t f)) = mass (uniform I A) (fun f ↦ E (run t f)) := by
  classical
  let T := (univ.image (run t)).filter E
  have split (w : (I → A) → ℚ) : mass w (fun f ↦ E (run t f)) =
      ∑ r ∈ T, mass w (fun f ↦ run t f = r) := by
    simp_rw [mass_sum, ← sum_filter]
    rw [sum_fiberwise_eq_sum_filter]; apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext f; simp [T]
  rw [split, split]; apply Finset.sum_congr rfl
  rintro ⟨l, b⟩ hr
  obtain ⟨f, _, hf⟩ := mem_image.mp (mem_filter.mp hr).1
  have hb := budget f; rw [hf] at hb
  exact (transcript hp t l b hb).trans (transcript (uniform_wise k) t l b hb).symm

omit [DecidableEq I] [Fintype I] [Fintype A] in
/-- **Consistency test for a log.** Over a nonempty finite answer alphabet, a proposed
sequence of input/answer pairs extends to a table exactly when all repeated inputs carry
the same answer. The separate requirement that a log follow the tree is not imposed here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, only prescribes distinct inputs. This finite partial-function
extension criterion handles repeated observations explicitly. -/
public theorem consistent (l : List (I × A)) :
    (∃ f : I → A, ∀ e ∈ l, f e.1 = e.2) ↔ ∀ e ∈ l, ∀ d ∈ l, e.1 = d.1 → e.2 = d.2 := by
  classical
  constructor
  · rintro ⟨f, h⟩ e he d hd eqn; rw [← h e he, ← h d hd, eqn]
  · intro h
    let f (i : I) := if hi : ∃ a : A, (i, a) ∈ l then hi.choose else Classical.arbitrary A
    refine ⟨f, ?_⟩; rintro ⟨i, a⟩ ha
    have hi : ∃ b : A, (i, b) ∈ l := ⟨a, ha⟩
    simpa [f, hi] using h (i, hi.choose) hi.choose_spec (i, a) ha rfl

/-- **Even-parity word law.** At $k+1$ binary positions (bits in $\mathbb F_2$), assign
twice the all-table uniform mass to words of even parity and zero to odd words. An unqueried
bit will balance every prescription on at most $k$ coordinates, including $k=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, uses a polynomial construction. This different parity family is
used here to test the distinct-query threshold. -/
@[expose] public def evenLaw (k : ℕ) (f : Fin (k + 1) → ZMod 2) : ℚ :=
  if ∑ i, f i = 0 then 2 * uniform _ _ f else 0

private theorem parity_balance {k : ℕ} (S : Finset (Fin (k + 1))) (hs : S.card ≤ k)
    (u : Fin (k + 1) → ZMod 2) :
    mass (evenLaw k) (fun f ↦ ∀ i ∈ S, f i = u i) =
      mass (uniform _ _) (fun f ↦ ∀ i ∈ S, f i = u i) := by
  classical
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card (show S.card < univ.card by simpa using hs)
  let flip := Equiv.addRight (Pi.single (M := fun _ ↦ ZMod 2) j (1 : ZMod 2))
  let P (f : Fin (k + 1) → ZMod 2) := ∀ i ∈ S, f i = u i
  have hp (f) : P (flip f) ↔ P f := by
    unfold P; apply forall_congr'; intro i; apply forall_congr'; intro hi
    have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    change f i + Pi.single (M := fun _ ↦ ZMod 2) j (1 : ZMod 2) i = u i ↔ _; simp [hne]
  have hpar (f) : (∑ i, flip f i) = (∑ i, f i) + 1 := by
    change (∑ i, (f i + Pi.single (M := fun _ ↦ ZMod 2) j (1 : ZMod 2) i)) = _
    simp [sum_add_distrib, Pi.single_apply]
  let g (f : Fin (k + 1) → ZMod 2) := if P f then evenLaw k f else 0
  have hbit : ∀ b : ZMod 2, b + 1 = 0 ↔ b ≠ 0 := by decide
  have eqn (f) : g (flip f) + g f = 2 * (if P f then uniform _ _ f else 0) := by
    by_cases h : P f <;> by_cases he : ∑ i, f i = 0 <;>
      simp [g, evenLaw, hp, h, hpar, hbit, he, uniform]
  have hsum := congrArg (fun a : (Fin (k + 1) → ZMod 2) → ℚ ↦ ∑ f, a f) (funext eqn)
  change (∑ f, (g (flip f) + g f)) = ∑ f, 2 * (if P f then uniform _ _ f else 0) at hsum
  rw [sum_add_distrib, Equiv.sum_comp flip g, ← mul_sum] at hsum
  rw [mass_sum, mass_sum]; change (∑ f, g f) = ∑ f, if P f then uniform _ _ f else 0
  linarith

/-- **The even-parity law has uniform $k$-coordinate marginals.** On $k+1$ binary inputs,
any fixed prescription on $s≤k$ distinct inputs has probability $2^{-s}$, including $s=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72, formulates uniform marginals. This example proves them without
polynomial interpolation by pairing tables at an unused bit. -/
public theorem even_wise (k : ℕ) : KWise k (evenLaw k) := by
  refine ⟨fun f ↦ ?_, fun S hs u ↦ (parity_balance S hs u).trans ((uniform_wise k).2 S hs u)⟩
  unfold evenLaw; split_ifs <;> simp [uniform]

private def readSum {I : Type*} : List I → ZMod 2 → Tree I (ZMod 2) (ZMod 2)
  | [], a => .leaf a
  | i :: is, a => .ask i fun b ↦ readSum is (a + b)

omit [DecidableEq I] [Fintype I] in
private theorem read_spec (is : List I) (a : ZMod 2) (f : I → ZMod 2) :
    (run (readSum is a) f).2 = a + (is.map f).sum ∧ (run (readSum is a) f).1.map Prod.fst = is := by
  induction is generalizing a with
  | nil => simp [readSum, run]
  | cons i is ih => simpa [readSum, run, add_assoc] using ih (a + f i)

/-- **One extra query separates the laws.** For every $k$, a tree reading all $k+1$ bits
has probability one of returning zero on the even-parity law and probability one half on the
uniform table. Every run asks exactly those $k+1$ distinct inputs, each once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Proposition 3.33, p. 72, asserts fixed-input uniformity for polynomial tables. This
tightness example uses a parity law and an explicit query tree instead. -/
public theorem sharp (k : ℕ) : ∃ t : Tree (Fin (k + 1)) (ZMod 2) (ZMod 2),
    (∀ f, (run t f).1.map Prod.fst = List.finRange (k + 1)) ∧
    mass (evenLaw k) (fun f ↦ (run t f).2 = 0) = 1 ∧
    mass (uniform _ _) (fun f ↦ (run t f).2 = 0) = 1 / 2 := by
  classical
  let t := readSum (List.finRange (k + 1)) 0
  have he (f : Fin (k + 1) → ZMod 2) : (run t f).2 = ∑ i, f i := by
    rw [(read_spec ..).1, zero_add]; rw [← List.ofFn_eq_map, Fin.sum_ofFn]
  refine ⟨t, fun f ↦ (read_spec _ _ f).2, ?_⟩
  have hnorm := (even_wise k).2 ∅ (by simp) 0
  have ht : mass (evenLaw k) (fun _ ↦ True) = 1 := by simpa [mass] using hnorm
  have h := calc mass (evenLaw k) (fun f ↦ (run t f).2 = 0) = mass (evenLaw k) (fun _ ↦ True) := by
                   rw [mass_sum, mass_sum]; apply Finset.sum_congr rfl; intro f _
                   by_cases hh : ∑ i, f i = 0 <;> simp [he, hh, evenLaw]
                 _ = 1 := ht
  refine ⟨h, ?_⟩
  have hh : mass (evenLaw k) (fun f ↦ (run t f).2 = 0) =
      2 * mass (uniform _ _) (fun f ↦ (run t f).2 = 0) := by
    rw [mass_sum, mass_sum, mul_sum]; apply Finset.sum_congr rfl; intro f _
    by_cases hh : ∑ i, f i = 0 <;> simp [he, hh, evenLaw]
  linarith

end MathlibExt.Probability.AdaptiveIndependentTables
