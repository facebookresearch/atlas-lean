/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Cooperative binary hat guesses with abstention

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.18(2)–(4), pp. 25–26, asks for the optimal sink
fraction, its upper bound and attainment at Hamming lengths. The general sharpness result here
is conditional on a supplied radius-one perfect code, with a concrete three-hat example.
-/

public section

namespace HatGuess

open Finset

/-- **Assignment of binary hats.**
With $n$ players, record one Boolean per player, including the unique empty assignment for $n=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18, pp. 25–26. -/
abbrev Hats (n : ℕ) := Fin n → Bool

/-- **Strategy with the player's own hat hidden.**
For $n$ players, the rule of player $i$ receives only colors at indices different from $i$.
Its result is `none` for abstention or `some b` for a guess of color $b$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18, pp. 25–26; §1.10 credits the hat problem to Ebert, Merkle and Vollmer. -/
abbrev Strategy (n : ℕ) := (i : Fin n) → ({j : Fin n // j ≠ i} → Bool) → Option Bool

private abbrev action {n : ℕ} (S : Strategy n) (x : Hats n) (i : Fin n) := S i (fun j ↦ x j)

/-- **Collective win.**
For a strategy $S$ and assignment $x$ of $n$ hats, at least one guess is correct and no player
guesses the opposite color. An all-abstention outcome therefore loses.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18, pp. 25–26. -/
abbrev Wins {n : ℕ} (S : Strategy n) (x : Hats n) :=
  (∃ i, S i (fun j ↦ x j) = some (x i)) ∧ ∀ i, S i (fun j ↦ x j) ≠ some (!(x i))

/-- **Single-hat flip.**
Change bit $i$ in an $n$-hat assignment $x$, leaving all other players' hats fixed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(2)–(3), p. 26. -/
@[expose] def flip {n : ℕ} (x : Hats n) (i : Fin n) : Hats n :=
  fun j ↦ if j = i then !(x j) else x j

private lemma flip_flip {n} (x : Hats n) (i : Fin n) : flip (flip x i) i = x := by
  funext j; by_cases h : j = i <;> simp [flip, h]

private lemma action_flip {n} (S : Strategy n) (x : Hats n) (i : Fin n) :
    action S (flip x i) i = action S x i := by
  apply congrArg (S i); funext j; simp [flip, j.property]

/-- **A correct guess is wrong at the flipped neighbor.**
For any $n$-player strategy $S$, assignment $x$ and index $i$, suppose that $i$ guesses
correctly at $x$. On changing only the hat at $i$, the observation at $i$ is unchanged, so
the new assignment loses regardless of all other guesses.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.18(2)–(3), p. 26, asks for the graph formulation
and upper bound. The flipped-neighbor loss lemma is proved here from the fact that a player
cannot observe their own bit. -/
theorem loses_after_flip {n : ℕ} (S : Strategy n) (x : Hats n) (i : Fin n)
    (hi : S i (fun j ↦ x j) = some (x i)) : ¬ Wins S (flip x i) := by
  intro h
  apply h.2 i
  change action S (flip x i) i = some (!(flip x i i))
  rw [action_flip S x i]; simpa [flip] using hi

/-- **Directed binary cube subgraph.**
At each $n$-hat vertex $x$, an arc flag at `some i` points to the assignment with bit $i$
flipped; `none` allows a self-loop. Opposite directions on the same edge are independent flags.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(2)–(3), p. 26. -/
abbrev Graph (n : ℕ) := Hats n → Option (Fin n) → Bool

/-- **Sink with a nonempty incoming neighborhood.**
For a directed binary cube graph $G$ and vertex $x$, require an incoming edge from a distinct
neighbor and no outgoing edge, including no loop. These are exactly the vertices counted by
$K(G)$: a loop can never serve as the incoming edge at an out-degree-zero vertex.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(2), p. 26. -/
abbrev Sink {n : ℕ} (G : Graph n) (x : Hats n) :=
  (∃ i, G (flip x i) (some i) = true) ∧ ∀ j, G x j = false

private def fromRule {n} (S : Strategy n) : Graph n := fun x j ↦ match j with
  | none => false
  | some i => decide (action S x i = some (!(x i)))

private lemma sink_rule {n} (S : Strategy n) (x : Hats n) : Sink (fromRule S) x ↔ Wins S x := by
  have hin (i : Fin n) : fromRule S (flip x i) (some i) = true ↔ action S x i = some (x i) := by
    change decide (action S (flip x i) i = some (!(flip x i i))) = true ↔ _
    rw [decide_eq_true_eq, action_flip S x i]; simp [flip]
  change (_ ∧ _) ↔ (∃ i, action S x i = some (x i)) ∧ _
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩; exact ⟨⟨i, (hin i).mp hi⟩, fun j ↦ by simpa [fromRule] using h (some j)⟩
  · rintro ⟨⟨i, hi⟩, h⟩; refine ⟨⟨i, (hin i).mpr hi⟩, ?_⟩
    rintro (_ | j); exacts [rfl, by simpa [fromRule] using h j]

/-- **Two possible completions of a local view.**
For a player $i$ among $n$, retain the supplied view on every other index and put the
hypothetical color $b$ at $i$. This uses no information about the player's actual color.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.18(2), p. 26, asks for the graph formulation. The
two-completion operation is defined here to implement local observations. -/
@[expose] def fill {n} (i : Fin n) (v : {j : Fin n // j ≠ i} → Bool) (b : Bool) : Hats n :=
  fun j ↦ if h : j = i then b else v ⟨j, h⟩

private def fromGraph {n} (G : Graph n) : Strategy n := fun i v ↦
  let f := G (fill i v false) (some i)
  let t := G (fill i v true) (some i)
  if f = t then none else some f

private lemma graph_correct {n} (G : Graph n) (x : Hats n) (i : Fin n) :
    action (fromGraph G) x i = some (x i) ↔
      G (flip x i) (some i) = true ∧ G x (some i) = false := by
  have self : fill i (fun j ↦ x j) (x i) = x := by funext j; by_cases h : j = i <;> simp [fill, h]
  have other : fill i (fun j ↦ x j) (!(x i)) = flip x i := by
    funext j; by_cases h : j = i <;> simp [fill, flip, h]
  cases h : x i <;> simp only [h, Bool.not_false, Bool.not_true] at self other <;>
    simp only [action, fromGraph, self, other] <;> cases G x (some i) <;>
    cases G (flip x i) (some i) <;> decide

private lemma sink_wins {n} (G : Graph n) (x : Hats n) (hx : Sink G x) : Wins (fromGraph G) x := by
  obtain ⟨⟨i, hi⟩, h⟩ := hx
  refine ⟨⟨i, (graph_correct G x i).mpr ⟨hi, h _⟩⟩, ?_⟩
  intro j hj
  have hh := (graph_correct G (flip x j) j).mp (by
    rw [action_flip (fromGraph G) x j, show flip x j j = !(x j) by simp [flip]]; exact hj)
  rw [flip_flip, h] at hh; simp at hh

/-- **Maximum win count equals maximum positive-sink count.**
For $n$ binary hats, optimize over all local strategies or over all directed cube subgraphs.
The resulting counts agree. Division by $2^n$ gives the same optima under the fair assignment
law. A bidirectional or absent edge can be made an abstention when realizing graph sinks.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(2), p. 26. -/
theorem max_wins_eq_max_sinks (n : ℕ) :
    univ.sup (fun S : Strategy n ↦ (univ.filter (Wins S)).card) =
      univ.sup (fun G : Graph n ↦ (univ.filter (Sink G)).card) := by
  apply le_antisymm <;> apply Finset.sup_le <;> intro a _
  · have h : univ.filter (Wins a) = univ.filter (Sink (fromRule a)) :=
      filter_congr fun x _ ↦ (sink_rule a x).symm
    rw [h]; exact le_sup (f := fun G ↦ (univ.filter (Sink G)).card) (mem_univ (fromRule a))
  · have h : univ.filter (Sink a) ⊆ univ.filter (Wins (fromGraph a)) := fun x hx ↦
      mem_filter.mpr ⟨mem_univ _, sink_wins a x (mem_filter.mp hx).2⟩
    exact (card_le_card h).trans
      (le_sup (f := fun S ↦ (univ.filter (Wins S)).card) (mem_univ (fromGraph a)))

/-- **A sink charges a nonsink and one coordinate.**
In any directed cube graph on $n$ binary hats, the number of positive-in-degree sinks is at
most $n$ times the number of remaining vertices. Choose one incoming flip at each sink; its
tail has an outgoing edge, and the tail and coordinate uniquely recover the sink.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.18(3), p. 26, asks for the sink-fraction upper
bound from the out-degree bound. The injection from sinks into nonsinks paired with a
coordinate is the counting proof used here. -/
theorem sink_count_le {n : ℕ} (G : Graph n) :
    (univ.filter (Sink G)).card ≤ n * (univ.filter fun x ↦ ¬ Sink G x).card := by
  classical
  let S := univ.filter (Sink G)
  let L := univ.filter (fun x ↦ ¬ Sink G x)
  have h (x : S) := (mem_filter.mp x.property).2
  let idx (x : S) := (h x).1.choose
  let tail (x : S) : L := ⟨flip x (idx x), mem_filter.mpr ⟨mem_univ _, fun hy ↦ by
    have h₀ := hy.2 (some (idx x)); have h₁ := (h x).1.choose_spec
    change G (flip x (idx x)) (some (idx x)) = true at h₁; simp_all⟩⟩
  let f (x : S) : Fin n × L := (idx x, tail x)
  have hf : Function.Injective f := by
    intro x y hxy
    have hi : idx x = idx y := congrArg Prod.fst hxy
    have ht : flip x (idx x) = flip y (idx y) := congrArg (fun z ↦ (z.2 : L).val) hxy
    rw [← hi] at ht
    exact Subtype.ext (by simpa only [flip_flip] using congrArg (fun w ↦ flip w (idx x)) ht)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

/-- **Fair win probability.**
Sample an $n$-bit word uniformly, so hats are independent and fair. For a local strategy $S$,
measure its collective win event under this PMF and express the mass as a real number.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(2)–(4), pp. 25–26. -/
noncomputable def winProb {n : ℕ} (S : Strategy n) : ℝ :=
  ((PMF.uniformFintype (Hats n)).toOuterMeasure {x | Wins S x}).toReal

private theorem prob_count {n} (S : Strategy n) :
    winProb S = (univ.filter (Wins S)).card / (2 : ℝ) ^ n := by
  classical
  rw [winProb, PMF.toOuterMeasure_uniformFintype_apply, ENNReal.toReal_div]
  simp [Fintype.card_subtype]

/-- **Exact optimum over all local strategies.**
With $n$ independent fair hats, the greatest achievable win probability is the largest
positive-sink count of any directed cube subgraph divided by $2^n$. This is a maximum, not
merely an upper bound or an unattained supremum.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(2), p. 26. -/
theorem optimal_winProb (n : ℕ) : IsGreatest (Set.range (winProb (n := n)))
    ((univ.sup (fun G : Graph n ↦ (univ.filter (Sink G)).card) : ℕ) / (2 : ℝ) ^ n) := by
  rw [← max_wins_eq_max_sinks]
  let count (S : Strategy n) := (univ.filter (Wins S)).card
  obtain ⟨S, _, hS⟩ := univ.exists_mem_eq_sup univ_nonempty count
  constructor
  · exact ⟨S, (prob_count S).trans (by rw [hS])⟩
  · rintro _ ⟨T, rfl⟩
    rw [prob_count]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Finset.le_sup (f := count) (mem_univ T))

/-- **Universal cooperative hat bound.**
For $n$ players wearing independent fair binary hats, each player sees only the other hats and
either guesses their own bit or abstains. The probability that someone guesses and every guess
is correct is at most $n/(n+1)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(2)–(3), p. 26. -/
theorem winProb_le {n : ℕ} (S : Strategy n) : winProb S ≤ n / ((n : ℝ) + 1) := by
  have h := sink_count_le (fromRule S)
  simp only [sink_rule] at h
  have ht := card_filter_add_card_filter_not (s := univ) (Wins S)
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at ht
  rw [prob_count, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show (univ.filter (Wins S)).card * (n + 1) ≤ n * 2 ^ n by rw [← ht]; nlinarith)

/-- **Perfect binary code of radius one.**
A finite set $C$ of $n$-bit words is perfect here if every assignment belongs to the closed
Hamming ball of radius one around exactly one member of $C$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.18(4), p. 26, asks for an attaining graph at
$n=2^r-1$ and hints at Hamming codes. Unique radius-one covering is the hypothesis on a
supplied code used here. -/
abbrev Perfect {n : ℕ} (C : Finset (Hats n)) := ∀ x, ∃! c : C, x ∈ Hamming.ball c.val 1

/-- **Guess away from the code.**
Given a set $C$ of binary words of length $n$, player $i$ tests the two completions of the
observed hats. If precisely one completion belongs to $C$, guess the color of the other;
otherwise abstain. The rule is defined even if $C$ is not perfect.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.18(4), p. 26, suggests a Hamming code for
attainment. The two-completion rule guessing away from a given set, defined even without
perfectness, is constructed here. -/
@[expose] def codeStrategy {n : ℕ} (C : Finset (Hats n)) : Strategy n := fun i v ↦
  let f := decide (fill i v false ∈ C)
  let t := decide (fill i v true ∈ C)
  if f = t then none else some f

private lemma neighbor {n} {x y : Hats n} (hne : x ≠ y) (hd : hammingDist x y ≤ 1) :
    ∃ i, flip x i = y := by
  have hone : (univ.filter fun j ↦ x j ≠ y j).card = 1 := by
    change hammingDist x y = 1; have := hammingDist_pos.mpr hne; omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hone
  have mismatch (j) : x j ≠ y j ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun j ↦ x j ≠ y j) ↔ j ∈ ({i} : Finset _) by rw [hi])
  refine ⟨i, ?_⟩
  funext j
  by_cases h : j = i
  · exact (by simpa [flip, h] using (Bool.eq_not_of_ne ((mismatch i).mpr rfl).symm).symm)
  · simpa [flip, h] using not_not.mp (mt (mismatch j).mp h)

/-- **Perfect-code losses are precisely the codewords.**
Suppose $C$ is a set of $n$-bit assignments with a unique codeword at distance at most one
from every assignment. Each player guesses the color giving an assignment outside $C$ if
exactly one of their two completions lies in $C$; otherwise they abstain. The team makes at
least one guess and no wrong guesses on $x$ exactly when $x\notin C$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.18(4), p. 26, asks for an attaining graph at
Hamming lengths. Here the exact loss set is proved to be the supplied radius-one perfect code
for the particular guessing rule. -/
theorem wins_code_iff {n : ℕ} (C : Finset (Hats n)) (hp : Perfect C) (x : Hats n) :
    Wins (codeStrategy C) x ↔ x ∉ C := by
  let G : Graph n := fun w j ↦ match j with | none => false | some _ => decide (w ∈ C)
  change Wins (fromGraph G) x ↔ _
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩ hx
    have h := ((graph_correct G x i).mp hi).2
    simp [G, hx] at h
  · intro hx
    obtain ⟨c, hc, _⟩ := hp x
    have hne : x ≠ c.val := fun h ↦ hx (h ▸ c.property)
    obtain ⟨i, hi⟩ := neighbor hne (by
      simpa only [Hamming.mem_ball, hammingDist_comm c.val x] using hc)
    apply sink_wins
    refine ⟨⟨i, by simp [G, hi]⟩, ?_⟩
    rintro (_ | j); exacts [rfl, by simp [G, hx]]

private lemma perfect_card {n : ℕ} (C : Finset (Hats n)) (hp : Perfect C) :
    C.card * (n + 1) = 2 ^ n := by
  classical
  let ball (x : Hats n) := Hamming.ball x 1
  have cover : C.biUnion ball = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨c, hc, _⟩ := hp x
    exact mem_biUnion.mpr ⟨_, c.property, hc⟩
  have dis : (↑C : Set (Hats n)).PairwiseDisjoint ball := by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply hne
    exact congrArg Subtype.val ((hp _).unique (y₁ := ⟨a, ha⟩) (y₂ := ⟨b, hb⟩) hx hy)
  have count (x : Hats n) : (ball x).card = n + 1 := by
    simp [ball, Hamming.card_ball, sum_range_succ, Nat.add_comm]
  have h := congrArg Finset.card cover
  simpa only [Finset.card_biUnion dis, count, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- **Sharp probability from any perfect binary code.**
If $C$ is a radius-one perfect code on $n$ binary hats, its local guessing strategy attains
$n/(n+1)$ under independent fair hats. This assumes a perfect code at the indicated length;
it does not assert their existence at arbitrary lengths.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.18(4), p. 26, asks for existence at $n=2^r-1$.
Here the optimal probability follows from any supplied perfect binary radius-one code;
existence at the family of lengths is not proved here. -/
theorem winProb_code {n : ℕ} (C : Finset (Hats n)) (hp : Perfect C) :
    winProb (codeStrategy C) = n / ((n : ℝ) + 1) := by
  rw [prob_count]
  have hc := perfect_card C hp
  have he : univ.filter (Wins (codeStrategy C)) = Cᶜ := by ext x; simp [wins_code_iff C hp]
  rw [he, div_eq_div_iff (by positivity) (by positivity)]
  have ht := card_compl_add_card C
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at ht
  exact_mod_cast (show Cᶜ.card * (n + 1) = n * 2 ^ n by rw [← hc]; nlinarith)

/-- **Three players attain three quarters.**
Take the length-three repetition code consisting of the two constant assignments. Its radius-one
balls partition the eight assignments; guessing away from this code wins with fair probability
$3/4$. Thus this instance needs no assumption about the existence of Hamming codes.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.9, Exercise 1.18(4), p. 26 (length-three instance). -/
theorem three_player_sharp :
    let C : Finset (Hats 3) := {fun _ ↦ false, fun _ ↦ true}
    Perfect C ∧ winProb (codeStrategy C) = 3 / 4 := by
  intro C
  have h : Perfect C := by unfold Perfect ExistsUnique; decide
  exact ⟨h, by rw [winProb_code C h]; norm_num⟩

end HatGuess
