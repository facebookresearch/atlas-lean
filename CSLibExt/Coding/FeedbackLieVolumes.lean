/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Volume obstructions for binary questions with feedback and bounded lies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and Proposition 5.5(2), pp. 133–134; §5.5, Problems 5.1 and 5.7, pp. 159,
162–163. Vadhan treats open balls of fixed encodings and asks separately about querying an oracle
with two secrets. The feedback strategies here have one secret and an inclusive lie budget. Their
volumes, odd-size obstruction and sufficient capacity recursion are derived here.
-/

@[expose] public section
namespace Cslib.CodingTheory.FeedbackLieVolumes
open Finset

/-- **Fixed-depth binary questioning strategy.** A strategy with $n$ rounds may choose each
yes/no question about one secret according to the preceding replies. Its two children need
not ask the same next question. A transcript contains exactly $n$ replies, truthful or not.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, considers an oracle answering from either of two secrets. Here
there is one secret and a bounded number of false replies. -/
inductive Plan (X : Type*) : ℕ → Type _ where
  | done : Plan X 0
  | ask {n} (question : X → Bool) (child : Bool → Plan X n) : Plan X (n + 1)

/-- **Number of lies charged to a candidate.** On a prescribed reply transcript, follow the
branch selected by the actual reply, not by the candidate's truthful bit. Count the steps at
which these two bits differ. This is ordinary Hamming distance when questions ignore feedback.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133, defines relative Hamming distance between two fixed strings. This
unnormalized feedback discrepancy is defined here. -/
def lies {X : Type*} : {n : ℕ} → Plan X n → X → (Fin n → Bool) → ℕ
  | _, .done, _, _ => 0
  | _, .ask q child, x, w => (if q x = w 0 then 0 else 1) + lies (child (w 0)) x (Fin.tail w)

/-- **Remaining transcript volume per candidate.** Given $n$ future binary replies, an
inclusive lie budget $e$ and $d$ prior contradictions, count completions that remain possible.
One next reply costs nothing and the other costs one, irrespective of the future questions.
Exhausted candidates with $d>e$ count zero even at a leaf.

Sources: R. B. Ellis, V. Ponomarenko and C. H. Yan, arXiv math/0407504v2, §3, Eq. (2) and
Lemma 4, and §4, Eq. (4) (not read; unverified), for Berlekamp's state weight in the bounded-lie
game; grouping candidates by prior charge gives their state vector. Background:
Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(2), p. 134, on occupancy of open Hamming balls for fixed encodings. -/
def volume : ℕ → ℕ → ℕ → ℕ
  | 0,e,d => if d ≤ e then 1 else 0
  | n+1,e,d => volume n e d + volume n e (d+1)

private theorem margin (n e d : ℕ) : volume n e d = volume n e (d+1) +
    (if d ≤ e then n.choose (e-d) else 0) := by
  induction n generalizing d with
  | zero => rcases lt_trichotomy d e with h | rfl | h
            · have H : 0 < e-d := by omega
              simp [volume,h.le,show d+1 ≤ e by omega,Nat.choose_eq_zero_of_lt H]
            · simp [volume]
            · simp [volume,h.not_ge,show ¬d+1 ≤ e by omega]
  | succ n ih =>
    rw [volume,volume]; by_cases h : d < e
    · have diff : e-d = e-(d+1)+1 := by omega
      have A := ih d; have B := ih (d+1)
      simp only [ite_eq_left h.le,ite_eq_left (show d+1 ≤ e by omega)] at A B ⊢
      rw [diff] at A; rw [diff,Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one] at *; omega
    · rcases eq_or_lt_of_le (Nat.le_of_not_gt h) with rfl | h
      · have A := ih e; have B := ih (e+1); simp at A B ⊢; omega
      · have A := ih d; have B := ih (d+1); simp [h.not_ge,show ¬d+1 ≤ e by omega] at A B ⊢; omega

private theorem out (n e d : ℕ) (h : e < d) : volume n e d = 0 := by
  induction n generalizing d with
  | zero => simp [volume,h.not_ge]
  | succ n ih => simp [volume,ih d h,ih (d+1) (by omega)]

/-- **Binomial volume, including the radius boundary.** After $d≤e$ previous lies, a secret
has exactly the sum of the binomial coefficients through $e-d$ available over $n$ remaining
binary replies. This includes the entire cube when the remaining allowance is at least $n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.6, p. 135, defines entropy through the size of an open fixed-word ball. Here
the inclusive radius is an integer and previous lies are counted. -/
theorem binomial (n e d : ℕ) (h : d ≤ e) :
    volume n e d = ∑ j ∈ range (e-d+1), n.choose j := by
  suffices H : ∀ r d : ℕ, volume n (d+r) d = ∑ j ∈ range (r+1), n.choose j by
    simpa [Nat.add_sub_of_le h] using H (e-d) d
  intro r; induction r with
  | zero => intro d; simpa [out n d (d+1) (by omega)] using margin n d d
  | succ r ih =>
    intro d; rw [sum_range_succ]; have A := margin n (d+(r+1)) d
    rw [ite_eq_left (by omega),show d+(r+1)-d = r+1 by omega] at A
    rw [show d+(r+1)=d+1+r by omega] at A ⊢; rw [ih (d+1)] at A; exact A

private lemma split_cubes {n : ℕ} (g : (Fin (n + 1) → Bool) → ℕ) :
    ∑ w, g w = (∑ w : Fin n → Bool, g (Fin.cons false w)) +
      ∑ w : Fin n → Bool, g (Fin.cons true w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp g,Fintype.sum_prod_type]
  simp [add_comm]

/-- **Every strategy gives the same transcript count for one candidate.** For a fixed secret,
binary strategy of depth $n$, $d$ previously charged lies and inclusive budget $e$, the
number of admissible full reply strings is the remaining binomial volume. The transcripts
need not form an ordinary Hamming ball around the all-truthful transcript.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(2), p. 134, tests fixed encodings against received words. The feedback path
count is proved here by splitting both reply branches. -/
theorem candidate {X : Type*} {n : ℕ} (t : Plan X n) (x : X) (d e : ℕ) :
    ∑ w, (if d + lies t x w ≤ e then 1 else 0) = volume n e d := by
  induction t generalizing d with
  | done => simp [lies,volume]
  | ask q child ih =>
    rw [split_cubes,volume]; cases h : q x <;>
      simp only [lies,Fin.cons_zero,Fin.tail_cons,h,Bool.false_eq_true,Bool.true_eq_false,
        ite_true,ite_false,← Nat.add_assoc,Nat.add_zero,ih]; omega

/-- **Candidate lists and the exact feedback decoding condition.** Let the set of secrets be
finite. For each full reply string the list contains precisely the secrets whose prior and
new contradictions total at most $e$. A list-size bound must hold for *every* reply string,
not only along truthful paths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(2), p. 134, gives the corresponding open-ball occupancy condition for fixed
codes. Here the question at a node can depend on all past replies. -/
def feasible {X : Type*} [Fintype X] {n : ℕ} (t : Plan X n) (d : X → ℕ) (e : ℕ)
    (w : Fin n → Bool) :=
  univ.filter fun x ↦ d x + lies t x w ≤ e

/-- **Volume bound from a finite list capacity.** On a finite secret space, suppose every
leaf lists at most $L$ candidates at inclusive budget $e$ after prior charges $d(x)$. Then
the sum of all their remaining volumes cannot exceed $L2^n$. The argument double-counts
actual candidate–transcript pairs and requires no independence of the chosen questions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.1, p. 159, asks for a list-decoding rate bound against fixed-code open balls. The
feedback and nonuniform prior charges are treated here. -/
theorem packing {X : Type*} [Fintype X] {n : ℕ} (t : Plan X n) (d : X → ℕ) (e L : ℕ)
    (h : ∀ w, (feasible t d e w).card ≤ L) : ∑ x, volume n e (d x) ≤ L * 2^n := by
  have C : (∑ x, volume n e (d x)) = ∑ w, (feasible t d e w).card := by
    calc
      _ = ∑ x, ∑ w, (if d x + lies t x w ≤ e then 1 else 0) :=
        sum_congr rfl fun x _ ↦ (candidate t x (d x) e).symm
      _ = _ := by rw [sum_comm]; simp [feasible,sum_boole]
  rw [C]; simpa [Fintype.card_pi,mul_comm] using sum_le_sum (s := univ) fun w _ ↦ h w

private theorem child_bound {X : Type*} [Fintype X] {n : ℕ} (q : X → Bool)
    (c : Bool → Plan X n) (d : X → ℕ) (e L : ℕ)
    (h : ∀ w, (feasible (.ask q c) d e w).card ≤ L) (b : Bool) :
    ∑ x, volume n e (d x + if q x = b then 0 else 1) ≤ L * 2^n := by
  apply packing (c b); intro w
  simpa only [feasible,lies,Fin.cons_zero,Fin.tail_cons,add_assoc] using h (Fin.cons b w)


/-- **The first question is a weighted partition.** Fix a finite secret space, prior charges
$d(x)$, inclusive lie budget $e$, a yes/no question and $n$ later questions. For either reply
$b$, start with the baseline volume obtained by charging *every* secret one extra lie. Add
$\binom n{e-d(x)}$ for each still-feasible secret answering $b$ truthfully. The two resulting
weights add to the pre-question volume. Thus the baseline cannot be redistributed by the query.

Sources: R. B. Ellis, V. Ponomarenko and C. H. Yan, arXiv math/0407504v2, §3, Eq. (2) and
Lemma 4, and §4, Eq. (4) (not read; unverified), for Berlekamp's weight conservation and
binomial margins, which give these split identities once candidates are grouped by prior charge.
Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, on questions about two possible secrets. The list-capacity uses
of the split (the odd-size obstruction and the capacity recursion) are proved here. -/
theorem split {X : Type*} [Fintype X] (q : X → Bool) (d : X → ℕ) (n e : ℕ) :
    let W (b : Bool) := ∑ x, volume n e (d x + if q x = b then 0 else 1)
    (∀ b, W b = (∑ x, volume n e (d x+1)) +
      ∑ x ∈ univ.filter (fun x ↦ q x = b ∧ d x ≤ e), n.choose (e - d x)) ∧
      W false + W true = ∑ x, volume (n + 1) e (d x) := by
  intro W; constructor
  · intro b; dsimp only [W]; rw [sum_filter,← sum_add_distrib]; apply sum_congr rfl; intro x _
    by_cases h : q x = b
    · simp only [h,ite_true,Nat.add_zero,true_and]; exact margin n e (d x)
    · simp [h]
  · dsimp only [W]; rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
    cases h : q x <;> simp [volume,add_comm]

/-- **Integer first-split obstruction for an odd number of secrets.** Suppose the finite
secret space has $2r+1$ elements, none charged a prior lie, and that after every reply
transcript of an adaptive strategy of depth $n+1$ at most $L$ secrets are charged at most $e$
lies. Then $(2r+1)\,V(n+1,e,0)+\binom ne\le L\cdot 2^{n+1}$, where $V(n+1,e,0)$ is the
remaining volume `volume (n + 1) e 0`. Call $\binom ne$ the marginal layer; it need not be
central, and it is zero when $e>n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.1, p. 159, asks for the fixed-code list rate bound. The parity penalty under
adaptive feedback is proved here; no textbook sufficiency claim is made. -/
theorem odd_penalty {X : Type*} [Fintype X] {r n : ℕ} (hX : Fintype.card X = 2 * r + 1)
    (t : Plan X (n + 1)) (e L : ℕ) (h : ∀ w, (feasible t (fun _ ↦ 0) e w).card ≤ L) :
    (2 * r + 1) * volume (n + 1) e 0 + n.choose e ≤ 2*(L*2^n) := by
  cases t with
  | ask q c =>
    let cnt (b : Bool) := (univ.filter (fun x : X ↦ q x = b)).card
    have tot : cnt false + cnt true = 2 * r + 1 := by
      have E := sum_card_fiberwise_eq_card_filter (univ : Finset X) (univ : Finset Bool) q
      simpa [cnt,hX,add_comm] using E
    obtain ⟨b,hb⟩ : ∃ b, r+1 ≤ cnt b := by
      by_cases a : r+1 ≤ cnt false
      · exact ⟨false,a⟩
      · exact ⟨true,by omega⟩
    have B := child_bound q c (fun _ ↦ 0) e L h b
    have B := ((split q (fun _ ↦ 0) n e).1 b).symm.le.trans B
    simp only [Nat.zero_add,Nat.zero_le,and_true,Nat.sub_zero,sum_const,card_univ,nsmul_eq_mul,hX]
      at B
    change (2 * r + 1)*volume n e 1 + cnt b * n.choose e ≤ _ at B
    have V := margin n e 0; simp only [Nat.zero_add, Nat.zero_le,ite_true,Nat.sub_zero] at V
    rw [volume,V]; have S := Nat.mul_le_mul_right (n.choose e) hb
    nlinarith only [S,B]


private theorem balance {X : Type*} (s : Finset X) (g : X → ℕ) (C : ℕ)
    (hc : ∀ x ∈ s, g x ≤ C) : ∃ q : X → Bool,
    let F := ∑ x ∈ s, if q x = false then g x else 0
    let T := ∑ x ∈ s, if q x = true then g x else 0
    F ≤ T+C ∧ T ≤ F+C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ false,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨q,H⟩ := ih (fun x hx ↦ hc x (mem_insert_of_mem hx))
    let F := ∑ x ∈ s, if q x = false then g x else 0
    let T := ∑ x ∈ s, if q x = true then g x else 0
    have A := hc a (mem_insert_self ..); change F ≤ T+C ∧ T ≤ F+C at H
    let b := decide (T ≤ F); let Q := Function.update q a b
    have E (v : Bool) : (∑ x ∈ insert a s, if Q x = v then g x else 0) =
        (if b=v then g a else 0) + ∑ x ∈ s, if q x=v then g x else 0 := by
      rw [sum_insert ha]; congr 1
      · simp [Q]
      · apply sum_congr rfl; intro x hx; simp [Q,Function.update_of_ne (ne_of_mem_of_not_mem hx ha)]
    refine ⟨Q,?_⟩; dsimp only; rw [E,E]; change
      (if b=false then g a else 0) + F ≤ (if b=true then g a else 0) + T + C ∧ _
    by_cases order : T ≤ F <;> simp [b,order] <;> omega

/-- **Every state admits a nearly even next question.** For finitely many secrets with any
prior lie counts, suppose every feasible candidate's marginal layer $\binom n{e-d(x)}$ is at
most $C$. There is one binary question for which either child volume, doubled, is at most
the parent volume plus $C$. The question need not belong to a restricted query class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, pp. 162–163, asks about queries in the two-secret model. This balancing by lie
layers is proved here for one secret. -/
theorem balanced_question {X : Type*} [Fintype X] (d : X → ℕ) (n e C : ℕ)
    (hc : ∀ x, d x ≤ e → n.choose (e - d x) ≤ C) : ∃ q : X → Bool, ∀ b,
    2 * (∑ x, volume n e (d x + if q x=b then 0 else 1)) ≤
      (∑ x, volume (n + 1) e (d x)) + C := by
  classical
  let g (x : X) := if d x ≤ e then n.choose (e - d x) else 0
  obtain ⟨q,H⟩ := balance univ g C (fun x _ ↦ by by_cases h : d x ≤ e <;> simp [g,h,hc])
  have R := split q d n e
  let W (b : Bool) := ∑ x, volume n e (d x + if q x=b then 0 else 1)
  have E (b : Bool) : W b = (∑ x, volume n e (d x+1)) +
      ∑ x, if q x=b then g x else 0 := by
    apply (R.1 b).trans; congr 1; rw [sum_filter]; apply sum_congr rfl; intro x _
    by_cases h : q x=b <;> simp [h,g]
  have S : W false + W true = _ := R.2
  refine ⟨q,fun b ↦ ?_⟩; change 2*W b ≤ _; rw [← S]
  cases b <;> rw [E,E] <;> dsimp only at H <;> omega

/-- **Sufficient capacity for a feedback list strategy.** Fix $e$ allowed lies. Let $B_j$ be
a nonnegative integer capacity at remaining depth $j$, with $B_0=L$. If at each step $j<n$
there is a bound $C$ on every possible active layer $\binom ji$ for $0\le i\le e$ such that
$B_{j + 1}+C≤2B_j + 1$, then any finite state of volume at most $B_n$ has a depth-$n$ strategy
listing at most $L$ at every leaf. The extra one uses integrality when rounding both children.
Unlike the sphere bound alone, this is a sufficient test; it is not claimed to be necessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.1, p. 159, asks for a necessary fixed-code rate bound. The adaptive strategy and
sufficient capacity recursion are local results. -/
theorem attainable {X : Type*} [Fintype X] (n e : ℕ) (B : ℕ → ℕ) (d : X → ℕ)
    (hc : ∀ j < n, ∃ C, (∀ i ≤ e, j.choose i ≤ C) ∧ B (j + 1) + C ≤ 2 * B j + 1)
    (fit : (∑ x, volume n e (d x)) ≤ B n) :
    ∃ t : Plan X n, ∀ w, (feasible t d e w).card ≤ B 0 := by
  classical
  induction n generalizing d with
  | zero => exact ⟨.done, fun _ ↦ by simpa [volume,feasible,lies,sum_boole] using fit⟩
  | succ n ih =>
    obtain ⟨C,hC,cap⟩ := hc n (by omega)
    obtain ⟨q,hq⟩ := balanced_question d n e C (fun x _ ↦ hC _ (Nat.sub_le ..))
    let u (b : Bool) (x : X) := d x + if q x=b then 0 else 1
    have kids (b : Bool) : ∃ child : Plan X n, ∀ w, (feasible child (u b) e w).card ≤ B 0 := by
      apply ih (u b) (fun j hj ↦ hc j (by omega)); have H := hq b
      change 2*(∑ x, volume n e (u b x)) ≤ _ at H; omega
    refine ⟨.ask q (fun b ↦ (kids b).choose),fun w ↦ ?_⟩
    simpa only [feasible,lies,u,add_assoc] using (kids (w 0)).choose_spec (Fin.tail w)

end Cslib.CodingTheory.FeedbackLieVolumes
