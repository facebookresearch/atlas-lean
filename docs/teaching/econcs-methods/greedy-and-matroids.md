# Greedy choice and matroids (weeks 1–4)

Part of [Mathematical methods for economics and computation](README.md).

Throughout these four weeks the running example is a manager who can fund some of the projects $a$, $b$ and $c$. Projects $a$ and $b$ are small and can run together; project $c$ needs the whole team. In the Lean tests the three projects are the elements of `Fin 3`, with $c = 0$, $a = 1$ and $b = 2$.

Paths below are relative to the repository root. The greedy algorithm lives in the namespace `Cslib.Algorithms.Lean.TimeM`:

- `matroidGreedyScan`, `matroidGreedy`, `matroidGreedyScan_spec`, `matroidGreedy_indep`, `matroidGreedy_isBase`, `card_filter_le_matroidGreedy`, `matroidGreedy_optimal` and `matroidGreedy_time` in [CSLibExt/Algorithms/Lean/Greedy/MatroidGreedy.lean](../../../CSLibExt/Algorithms/Lean/Greedy/MatroidGreedy.lean);
- `IsIndepSystem`, `GreedyOptimal`, `augment_of_greedyOptimal`, `exists_matroid_of_greedyOptimal` and `greedyOptimal_iff_exists_matroid` in [CSLibExt/Algorithms/Lean/Greedy/GreedyMatroidCharacterization.lean](../../../CSLibExt/Algorithms/Lean/Greedy/GreedyMatroidCharacterization.lean);
- `matroidGreedy_int_optimal` in [CSLibExt/Algorithms/Lean/Greedy/GreedyAudit.lean](../../../CSLibExt/Algorithms/Lean/Greedy/GreedyAudit.lean).

The roadmap topic is [The matroid greedy algorithm](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/README.md). The exercises below are kernel-checked in [CSLibExtTest/Algorithms/Lean/Greedy/GreedyMatroidCharacterizationTests.lean](../../../CSLibExtTest/Algorithms/Lean/Greedy/GreedyMatroidCharacterizationTests.lean), in the namespace `CSLibExtTest.Algorithms.Lean.Greedy.GreedyMatroidCharacterizationTests`; older checks of the same results are in [CSLibExtTest/Algorithms/Lean/Greedy/GreedyAuditTests.lean](../../../CSLibExtTest/Algorithms/Lean/Greedy/GreedyAuditTests.lean).

## Week 1: feasible families

### Objectives

- State the two conditions of an independence system and check them on a finite family by listing subsets.
- Tell the empty set (a feasible choice: fund nothing) from the empty family (no choice is feasible).
- Read the oracle form `Finset α → Bool` of a family, and Mathlib's heredity lemma for matroids.

### Prerequisites

- `Cslib.Algorithms.Lean.TimeM.IsIndepSystem` ([source](../../../CSLibExt/Algorithms/Lean/Greedy/GreedyMatroidCharacterization.lean), [page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/is-indep-system.md)): a structure with two fields, `empty : indep ∅ = true` and `subset : ∀ ⦃S T⦄, T ⊆ S → indep S = true → indep T = true`.
- `Matroid.Indep.subset` ([Mathlib source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Matroid/Basic.lean)): in a matroid `M`, `M.Indep J → I ⊆ J → M.Indep I`.

### Lesson

A *family of feasible choices* on a finite ground set $E$ is a set $\mathcal F$ of subsets of $E$. It is an *independence system* when

1. $\emptyset \in \mathcal F$, and
2. it is *hereditary*: if $S \in \mathcal F$ and $T \subseteq S$, then $T \in \mathcal F$.

Atlas states the same two conditions for an oracle `indep : Finset α → Bool`, which answers whether a finite set is feasible. An algorithm sees the family only through such an oracle, one query at a time.

For the manager, the feasible portfolios are the subsets of $\{a, b\}$ together with the subsets of $\{c\}$:

$$\mathcal F = \{\emptyset, \{a\}, \{b\}, \{a, b\}, \{c\}\}.$$

*Heredity, checked member by member.* The subsets of $\{a, b\}$ are $\emptyset, \{a\}, \{b\}, \{a, b\}$, all in $\mathcal F$. The subsets of $\{c\}$ are $\emptyset$ and $\{c\}$, both in $\mathcal F$. The subsets of $\emptyset$, $\{a\}$ and $\{b\}$ are among those already listed. So $\mathcal F$ is hereditary, and it contains $\emptyset$: it is an independence system.

*An infeasible pair.* $\{a, c\}$ is not a subset of $\{a, b\}$, because it contains $c$, and it is not a subset of $\{c\}$, because it contains $a$. So $\{a, c\} \notin \mathcal F$, and likewise $\{b, c\} \notin \mathcal F$.

*The empty set versus the empty family.* The empty family $\mathcal F_0 = \{\}$ has no members, so condition 2 holds vacuously: there is no $S \in \mathcal F_0$ to test. Condition 1 fails, because $\emptyset \notin \mathcal F_0$. In words: "fund nothing" is a feasible plan in $\mathcal F$, while in $\mathcal F_0$ no plan at all is feasible. The distinction matters in week 4: the oracle that rejects everything satisfies the subset condition and, vacuously, the greedy optimality property, yet it is the independence test of no matroid. That is why `IsIndepSystem` asks for the field `empty`. The base test file [GreedyAuditTests.lean](../../../CSLibExtTest/Algorithms/Lean/Greedy/GreedyAuditTests.lean) checks this oracle (`acceptsNone`).

### Warm-up

Is $\mathcal G = \{\emptyset, \{a\}, \{a, b\}\}$ an independence system on $\{a, b, c\}$? If not, what is the smallest family containing $\mathcal G$ that is one?

**Solution.** $\emptyset \in \mathcal G$, but $\{b\} \subseteq \{a, b\} \in \mathcal G$ and $\{b\} \notin \mathcal G$, so $\mathcal G$ is not hereditary. Any independence system containing $\{a, b\}$ contains all its subsets, so the smallest one containing $\mathcal G$ is $\{\emptyset, \{a\}, \{b\}, \{a, b\}\}$, all subsets of $\{a, b\}$. Element $c$ belongs to no feasible set; it is a *loop*.

### Transfer

A delivery network has three roads $p$, $q$ and $r$ forming a triangle between three towns. A set of roads is feasible to build in the first phase if it contains no cycle. Show that the feasible sets form an independence system and list them.

**Solution.** A subset of an acyclic edge set is acyclic, since deleting edges cannot create a cycle, and the empty edge set is acyclic. The only cycle in a triangle uses all three edges, so the feasible sets are the eight subsets of $\{p, q, r\}$ except $\{p, q, r\}$ itself: every set of at most two roads. This is the forest family of a graph. Atlas defines it in general as `Cslib.Algorithms.Lean.GraphicMatroid.graphicMatroid` ([source](../../../CSLibExt/Algorithms/Lean/Greedy/GraphicMatroid.lean), [page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/graphic-matroid/graphic-matroid.md)), whose independent sets are the forests (`graphicMatroid_indep`). On the triangle it is the uniform matroid of rank two on three elements, the example of weeks 2–4.

### Where it is checked

`pairOrSingleton` is the oracle of $\mathcal F$ (it accepts exactly $\emptyset, \{0\}, \{1\}, \{2\}, \{1, 2\}$). `pairOrSingleton_isIndepSystem` proves both conditions and `pairOrSingleton_rejects_pair` proves that $\{c, a\} = \{0, 1\}$ is rejected.

## Week 2: exchange, bases and the greedy invariant

### Objectives

- State the augmentation and base-exchange properties and test them on small families.
- Define a base as a maximal independent set; explain why all bases of a matroid have the same size.
- State the invariant of the greedy scan and deduce that a scan over the whole ground set returns a base.
- Distinguish *maximal* (nothing can be added) from *maximum* (largest possible).

### Prerequisites

- `Matroid.IsBase.exchange` ([Mathlib source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Matroid/Basic.lean)): if $B_1$ and $B_2$ are bases and $e \in B_1 \setminus B_2$, some $y \in B_2 \setminus B_1$ makes $(B_1 \setminus \{e\}) \cup \{y\}$ a base.
- `Matroid.Indep.exists_isBase_superset` (same file): every independent set is contained in a base.
- `Cslib.Algorithms.Lean.TimeM.matroidGreedyScan_spec` ([source](../../../CSLibExt/Algorithms/Lean/Greedy/MatroidGreedy.lean), [page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/matroid-greedy-scan-spec.md)) and `Cslib.Algorithms.Lean.TimeM.matroidGreedy_isBase` ([page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/matroid-greedy-is-base.md)).

### Lesson

A *matroid* is an independence system with the *augmentation property*: if $I$ and $J$ are independent and $|I| < |J|$, some $e \in J \setminus I$ makes $I \cup \{e\}$ independent. A *base* is a maximal independent set. If two bases had sizes $|B_1| < |B_2|$, augmentation would add an element of $B_2$ to $B_1$ and keep it independent, contradicting maximality; so all bases of a matroid have the same size.

Three small matroids:

- *Free matroid* on $\{a, b\}$: every subset is independent; the only base is $\{a, b\}$.
- *Uniform matroid* $U_{2,3}$ on $\{a, b, c\}$: the sets of at most two elements; the bases are the three pairs. Exchange with $B_1 = \{a, b\}$, $B_2 = \{b, c\}$, $e = a$: the only $y \in B_2 \setminus B_1$ is $c$, and $\{b, c\}$ is a base.
- *Partition matroid* on $\{a, b, c, d\}$ with blocks $P_1 = \{a, b\}$ and $P_2 = \{c, d\}$: a set is independent when it has at most one element of each block. The bases are $\{a, c\}, \{a, d\}, \{b, c\}, \{b, d\}$. Exchange with $B_1 = \{a, c\}$, $B_2 = \{b, d\}$, $e = a$: $y = b$ gives the base $\{b, c\}$, while $y = d$ gives $\{c, d\}$, which is dependent. The property promises *some* $y$, not every one.

The manager's family $\mathcal F$ is not a matroid. Take $I = \{c\}$ and $J = \{a, b\}$: $|I| < |J|$, but $\{a, c\}$ and $\{b, c\}$ are infeasible, so no element of $J \setminus I$ augments $I$. Accordingly $\mathcal F$ has maximal sets of different sizes: $\{c\}$ is maximal (adding $a$ or $b$ breaks feasibility) with one element, and $\{a, b\}$ is maximal with two. A maximal feasible set need not be a maximum one.

*The greedy scan.* `matroidGreedyScan indep S L` starts from $S$, reads the list $L$ in order, and replaces the current set $T$ by $T \cup \{e\}$ whenever the oracle accepts $T \cup \{e\}$; `matroidGreedy indep L` starts from $\emptyset$. `matroidGreedyScan_spec` states its invariant for a matroid $M$ and an oracle that agrees with it (`hind : ∀ S, indep S = true ↔ M.Indep ↑S`): if $S$ is independent, the returned set $T$ is independent, and every listed $e \notin T$ has $T \cup \{e\}$ dependent. The second half holds because when $e$ was rejected the current set $T'$ was a subset of the final $T$; $T' \cup \{e\}$ was dependent, so its superset $T \cup \{e\}$ is dependent too (by heredity, read contrapositively). When the list contains exactly the ground set (`hground : ∀ x, x ∈ M.E ↔ x ∈ es`), every element outside $T$ has been rejected, so $T$ is maximal: `matroidGreedy_isBase` concludes that $T$ is a base.

*Worked scan.* Partition matroid, list $[d, a, c, b]$:

| Element | Current set | Test | Result |
|---|---|---|---|
| $d$ | $\emptyset$ | $\{d\}$: one element of $P_2$ | accept, $\{d\}$ |
| $a$ | $\{d\}$ | $\{a, d\}$: one of each block | accept, $\{a, d\}$ |
| $c$ | $\{a, d\}$ | $\{a, c, d\}$: two of $P_2$ | reject |
| $b$ | $\{a, d\}$ | $\{a, b, d\}$: two of $P_1$ | reject |

The result $\{a, d\}$ is independent, each rejected element is dependent with it, and it is a base.

### Warm-up

Scan $U_{2,3}$ in the order $[c, a, b]$ with no weights. Which set is returned, and is it a base?

**Solution.** $c$: $\{c\}$ has one element, accept. $a$: $\{a, c\}$ has two, accept. $b$: $\{a, b, c\}$ has three, reject. The result is $\{a, c\}$, a pair, hence a base; it agrees with `matroidGreedy_isBase`, since the list contains the whole ground set.

### Transfer

Run the same scan code on the manager's family $\mathcal F$, once in the order $[c, a, b]$ and once in the order $[a, b, c]$. Which conclusions of `matroidGreedyScan_spec` still hold, and what fails?

**Solution.** Order $[c, a, b]$: accept $c$; $\{a, c\}$ is infeasible, reject $a$; $\{b, c\}$ is infeasible, reject $b$; result $\{c\}$. Order $[a, b, c]$: accept $a$; accept $b$ (since $\{a, b\} \in \mathcal F$); $\{a, b, c\}$ is infeasible, reject $c$; result $\{a, b\}$. In both runs the returned set is feasible and every rejected element is infeasible together with it, so both are maximal: those two facts use only heredity. What fails is the matroid conclusion: the two maximal outputs have different sizes, so "maximal" does not imply "maximum", and the output depends on the order. `matroidGreedyScan_spec` does not apply, because no matroid $M$ satisfies `hind` for this oracle (proved in week 4).

### Where it is checked

`pairOrSingleton_singleton_maximal` ($\{c\}$ is maximal), `pairOrSingleton_card_lt` ($|\{c\}| < |\{a, b\}|$) and `pairOrSingleton_not_augment` (no element of $\{a, b\}$ augments $\{c\}$). `uniformTwoThree` is $U_{2,3}$ and `atMostTwo` its oracle (`atMostTwo_iff`). The partition-matroid scan is argued in the text only.

## Week 3: weighted optimization

### Objectives

- State exactly what `matroidGreedy_optimal` and `matroidGreedy_int_optimal` assume: an oracle that agrees with the matroid, a listing in nonincreasing weight order, the class of competitors, and the type and sign of the weights.
- Compute the layer-cake decomposition of a weight and use it to explain the proof.
- Say what the running-time statement counts and what it does not.
- Separate "best independent set" from "best base" when weights can be negative.

### Prerequisites

- `Cslib.Algorithms.Lean.TimeM.card_filter_le_matroidGreedy` ([page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/card-filter-le-matroid-greedy.md)), `Cslib.Algorithms.Lean.TimeM.matroidGreedy_optimal` ([page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/matroid-greedy-optimal.md)) and `Cslib.Algorithms.Lean.TimeM.matroidGreedy_time` ([page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/matroid-greedy-time.md)), all in [MatroidGreedy.lean](../../../CSLibExt/Algorithms/Lean/Greedy/MatroidGreedy.lean).
- `Cslib.Algorithms.Lean.TimeM.matroidGreedy_int_optimal` ([source](../../../CSLibExt/Algorithms/Lean/Greedy/GreedyAudit.lean), [page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/optimality-of-greedy-algorithms/matroid-greedy-int-optimal.md)).

### Lesson

*What CLRS proves and what Atlas states.* CLRS §16.4 runs GREEDY$(M, w)$ on a weighted matroid with strictly positive weights: sort the ground set by decreasing weight, then scan. Theorem 16.11 says the result is an optimal subset, an independent set of maximum weight. Atlas adapts this in three ways.

1. The input list is *already* sorted: `hsorted : es.Pairwise fun a b => w b ≤ w a` says that whenever $a$ comes before $b$, $w(b) \le w(a)$. Ties may appear in any order. Sorting is not part of the algorithm.
2. In `matroidGreedy_optimal` the weights are natural numbers, so they are nonnegative and may be zero, and the competitors are the finite independent sets whose elements occur in the list (`hIes`). If the list contains exactly the ground set, `matroidGreedy_isBase` adds that the result is a base, so it is a maximum-weight base.
3. In `matroidGreedy_int_optimal` the weights are integers that are nonnegative on the ground set (`hw : ∀ x ∈ M.E, 0 ≤ w x`), the list contains exactly the ground set (`hground`), and the result is a base that weighs at least every finite independent set.

The natural- and integer-weight interfaces allow zero. The [general optimality theorem](../../../CSLibExt/Algorithms/Lean/Greedy/MatroidGreedyNonneg.lean), `Cslib.Algorithms.Lean.TimeM.matroidGreedy_optimal_of_nonneg`, covers nonnegative real weights, including the positive weights of CLRS. The [irrational-weight exercise](../../../CSLibExtTest/Algorithms/Lean/Greedy/MatroidGreedyNonnegTests.lean) uses $\sqrt 2$, $\tfrac12$, and $\tfrac13$.

*Running time.* `matroidGreedy_time` says the computation charges exactly the length of the list: one tick per element, which stands for one oracle query. The cost of the oracle itself and the cost of sorting are not counted. This is a statement about the scan only.

*The layer-cake argument.* For a natural-number weight $w$ bounded by $W$ on a set $S$,

$$\sum_{x \in S} w(x) = \sum_{t=0}^{W-1} |\{x \in S : w(x) > t\}|,$$

because an element of weight $k$ is counted once for each threshold $t = 0, 1, \dots, k - 1$. `card_filter_le_matroidGreedy` proves that for every threshold $t$ and every independent $I$ drawn from the list, $I$ has at most as many elements heavier than $t$ as the greedy result $G$. The reason: in a sorted list, the elements heavier than $t$ form a prefix; after that prefix the greedy state is a maximal independent subset of it; and by augmentation no independent subset of the prefix is larger than a maximal one. Summing over $t$ gives $w(I) \le w(G)$, which is `matroidGreedy_optimal`.

*Worked example.* Partition matroid of week 2 with weights $w(a) = 5$, $w(b) = 7$, $w(c) = 4$, $w(d) = 1$. A valid listing is $[b, a, c, d]$. The scan accepts $b$, rejects $a$ (block $P_1$ is full), accepts $c$, rejects $d$; $G = \{b, c\}$ with weight $11$. Independent check over all bases: $\{a, c\} = 9$, $\{a, d\} = 6$, $\{b, c\} = 11$, $\{b, d\} = 8$; the maximum is $11$. Layer-cake check for $G$: thresholds $t = 0, 1, 2, 3$ count both $b$ and $c$, and $t = 4, 5, 6$ count only $b$, so $4 \cdot 2 + 3 \cdot 1 = 11$. For $I = \{a, d\}$: $t = 0$ counts both, $t = 1, \dots, 4$ count $a$, and $t = 5, 6$ count nothing: $2 + 4 = 6$, and at every threshold the count is at most $G$'s.

*Negative weights: independent sets versus bases.* Take the free matroid on one element $e$ with integer weight $w(e) = -1$. The scan of $[e]$ accepts $e$ and returns $\{e\}$, the only base, so among bases it is optimal. Among independent sets it is not: $\emptyset$ weighs $0 > -1$. The hypothesis `hw` of `matroidGreedy_int_optimal` fails exactly here. With natural-number weights the issue cannot arise.

### Warm-up

In $U_{2,3}$ give $c$ weight $5$ and $a$, $b$ weight $4$ each. Find every valid listing, run the scan on each, and verify optimality.

**Solution.** Nonincreasing order forces $c$ first; the tie between $a$ and $b$ allows $[c, a, b]$ and $[c, b, a]$. The first returns $\{c, a\}$ and the second $\{c, b\}$, both of weight $9$. Every independent set has at most two elements, and the two heaviest weigh $5 + 4 = 9$, so both outputs are optimal. Different valid listings may return different optimal bases; the theorem promises the weight, not the set.

### Transfer

Keep $U_{2,3}$ with $w(a) = 1$, $w(b) = 4$, $w(c) = 5$. (i) Someone scans the unsorted list $[a, c, b]$. What is returned? (ii) Someone scans the sorted list $[c]$, which omits $a$ and $b$. Compare the result with $\{b, c\}$. Which hypothesis of `matroidGreedy_optimal` fails in each case?

**Solution.** (i) The scan accepts $a$, accepts $c$ ($\{a, c\}$ has two elements) and rejects $b$; it returns $\{a, c\}$ of weight $6$, while $\{b, c\}$ weighs $9$. The listing violates `hsorted`: $a$ precedes $c$ although $w(c) > w(a)$. (ii) The scan returns $\{c\}$ of weight $5 < 9$. Here `hsorted` holds, but $\{b, c\}$ is not drawn from the list, so `hIes` fails and the theorem says nothing about it; `matroidGreedy_isBase` does not apply either, because `hground` fails.

### Where it is checked

`tieWeight` is the weight of the warm-up; `tieWeight_greedy_ret` computes both outputs, and `tieWeight_optimal_left` and `tieWeight_optimal_right` prove both optimal. The negative-weight boundary is `negSingleton_ret`, `negSingleton_isBase`, `negSingleton_base_optimal`, `negSingleton_not_indep_optimal` and `negWeight_not_nonneg`, for the free matroid `freeUnit` with oracle `acceptAll`. The partition-matroid example and the transfer are argued in the text.

## Week 4: the converse and capstone I

### Objectives

- State `GreedyOptimal` and the Rado–Edmonds characterization precisely.
- Produce, from a failure of augmentation, a weight function on which greedy is not optimal.
- Certify a non-matroid by four facts: the greedy output, its value, a better feasible set, and an upper bound on every feasible set.

### Prerequisites

- `Cslib.Algorithms.Lean.TimeM.GreedyOptimal` ([page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/greedy-optimal.md)), `Cslib.Algorithms.Lean.TimeM.augment_of_greedyOptimal` ([page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/augment-of-greedy-optimal.md)) and `Cslib.Algorithms.Lean.TimeM.greedyOptimal_iff_exists_matroid` ([page](../../../blueprint/roadmap/ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/greedy-optimal-iff-exists-matroid.md)), in [GreedyMatroidCharacterization.lean](../../../CSLibExt/Algorithms/Lean/Greedy/GreedyMatroidCharacterization.lean).

### Lesson

On a finite type $\alpha$, `GreedyOptimal indep` says: for every $w : \alpha \to \mathbb{N}$ and every duplicate-free list containing every element of $\alpha$ in nonincreasing order of $w$, the greedy result weighs at least as much as every set the oracle accepts. For an independence system (`hsys : IsIndepSystem indep`), `greedyOptimal_iff_exists_matroid hsys` says this holds exactly when some matroid on $\alpha$ with ground set `Set.univ` has the accepted finite sets as its independent sets. The backward direction is week 3. The forward direction rests on `augment_of_greedyOptimal`:

> If $I$ and $J$ are accepted and $|I| < |J|$, then some $e \in J \setminus I$ makes $I \cup \{e\}$ accepted.

*Proof idea.* Suppose no element of $J \setminus I$ augments $I$. Give weight $|I| + 2$ to the elements of $I$, weight $|I| + 1$ to those of $J \setminus I$, and $0$ to the rest, and list them in that order. The scan keeps all of $I$ (every subset of $I$ is accepted), then rejects every element of $J \setminus I$, and afterwards can add only elements of weight $0$. So greedy weighs $|I|(|I| + 2) = |I|^2 + 2|I|$. Every element of $J$ weighs at least $|I| + 1$ and $|J| \ge |I| + 1$, so $J$ weighs at least $(|I| + 1)^2 = |I|^2 + 2|I| + 1$, more than greedy: greedy is not optimal.

*Capstone I: the manager's family.* For $\mathcal F$, failure of augmentation occurs at $I = \{c\}$, $J = \{a, b\}$. The proof's weights are $|I| + 2 = 3$ on $c$ and $|I| + 1 = 2$ on $a$ and $b$.

1. *No element of $\{a, b\}$ augments $\{c\}$:* $\{a, c\}, \{b, c\} \notin \mathcal F$.
2. *The greedy return.* The only valid listings put $c$ first. On $[c, a, b]$ the scan accepts $c$ and rejects $a$ and $b$, returning $\{c\}$ with value $3$.
3. *A better feasible set.* $\{a, b\} \in \mathcal F$ with value $2 + 2 = 4$.
4. *Every feasible set is at most $4$.* The five feasible sets have values $\emptyset: 0$, $\{a\}: 2$, $\{b\}: 2$, $\{c\}: 3$, $\{a, b\}: 4$.

So the optimum is $4$, greedy returns $3$, $\mathcal F$ is not greedy-optimal, and by the theorem no matroid has $\mathcal F$ as its independent sets.

*Why `IsIndepSystem` needs the empty set.* The oracle that accepts nothing satisfies the subset condition and, vacuously, `GreedyOptimal`: there is no accepted set to compare with. But every matroid has $\emptyset$ independent. Without the field `empty` the characterization would be false; the base test `acceptsNone` in [GreedyAuditTests.lean](../../../CSLibExtTest/Algorithms/Lean/Greedy/GreedyAuditTests.lean) checks all three facts.

### Warm-up

Show that the oracle "at most two elements" on a three-element set is greedy-optimal without running greedy on any weight.

**Solution.** It accepts $\emptyset$, and a subset of a set with at most two elements has at most two elements, so it is an independence system. It is the independence test of the uniform matroid $U_{2,3}$, whose ground set is the whole set. By `greedyOptimal_iff_exists_matroid` it is greedy-optimal. Kernel-checked as `atMostTwo_greedyOptimal`.

### Transfer

Four projects: $a$ and $b$ can run together, $c$ and $d$ can run together, but no project of the first pair can run with one of the second. The feasible family is $\mathcal H = \{\emptyset, \{a\}, \{b\}, \{a, b\}, \{c\}, \{d\}, \{c, d\}\}$. Prove that $\mathcal H$ is not a matroid by exhibiting weights on which greedy fails, and compute both sides.

**Solution.** $\mathcal H$ is hereditary and contains $\emptyset$. Augmentation fails at $I = \{c\}$, $J = \{a, b\}$: $\{a, c\}$ and $\{b, c\}$ are infeasible. Use the proof's weights: $w(c) = 3$, $w(a) = w(b) = 2$ and $w(d) = 0$, listed as $[c, a, b, d]$. The scan accepts $c$, rejects $a$ and $b$, and then accepts $d$, since $\{c, d\} \in \mathcal H$. It returns $\{c, d\}$ with value $3 + 0 = 3$, while $\{a, b\}$ has value $4$. The zero-weight element added at the end does not change the value, as the proof anticipated. Unlike $\mathcal F$, the family $\mathcal H$ has all its maximal sets, $\{a, b\}$ and $\{c, d\}$, of the same size. Equal sizes of maximal sets therefore do not make a matroid: augmentation must also hold between a small set such as $\{c\}$ and a larger one such as $\{a, b\}$.

### Where it is checked

`pairOrSingleton_not_augment`, `pairOrSingleton_greedy_ret` (the scan of `[0, 1, 2]` returns `{0}`), `pairOrSingleton_greedy_value` (value $3$ under `pairWeight`), `pairOrSingleton_le_four` and `pairOrSingleton_optimum` (optimum $4$), `pairOrSingleton_not_greedyOptimal` (directly) and `pairOrSingleton_not_greedyOptimal_of_augment` (through `augment_of_greedyOptimal`), and `pairOrSingleton_not_matroid`. The four-project transfer is argued in the text.
