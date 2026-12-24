# Reachability in Petri nets is decidable

There is an algorithm that decides, given a [Petri net](place-transition-petri-nets.md) $(N, M_0)$ and a marking $M$, whether $M$ is in the [reachability set](reachability-set-and-reachability-graph.md) $R(N, M_0)$. Mayr gave the first complete proof, Kosaraju a simpler one; all known algorithms of that period require non-primitive-recursive space. Leroux's algorithm runs two searches in parallel, one for a firing sequence from $M_0$ to $M$ and one for a Presburger-definable inductive invariant that contains $M_0$ but not $M$.

## Depends on

- [Reachability set and reachability graph](reachability-set-and-reachability-graph.md)
- [Place/transition Petri nets](place-transition-petri-nets.md)

## Proof depends on

- [Non-reachability in Petri nets has a semilinear inductive invariant](decision-procedures/non-reachability-has-a-semilinear-inductive-invariant.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)
- [Quantifier elimination for Presburger arithmetic](../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)
- [Vector addition systems](vector-addition-systems.md)

## Expansion

- Prove that reachability of a marking in a Petri net with arc weights reduces effectively to reachability between two configurations of a [vector addition system](vector-addition-systems.md) (stated without proof in Leroux, 2010, Section 1).
- Prove that for a finite set $A \subseteq \mathbb Z^k$ and Presburger-definable sets $S, S' \subseteq \mathbb N^k$ such that no vector of $S'$ is reachable in $(s, A)$ for any $s \in S$, there are Presburger-definable sets $T \supseteq S$ and $T' \supseteq S'$ that partition $\mathbb N^k$ such that no vector of $T'$ is reachable in $(t, A)$ for any $t \in T$ (Leroux, 2010, Section 8, Theorem 8.3).
- Prove that for a finite set $A \subseteq \mathbb Z^k$ and vectors $s, s' \in \mathbb N^k$, the vector $s'$ is not reachable in the vector addition system $(s, A)$ if and only if some Presburger formula denotes a set $I \subseteq \mathbb N^k$ with $s \in I$, $s' \notin I$, and $x + a \in I$ whenever $x \in I$, $a \in A$ and $x + a \in \mathbb N^k$ (Leroux, 2010, Corollary 8.4).
- Prove that, given a finite set $A \subseteq \mathbb Z^k$, vectors $s, s' \in \mathbb N^k$ and a Presburger formula, it is decidable whether the set $I$ it denotes satisfies $s \in I$, $s' \notin I$, and $x + a \in I$ whenever $x \in I$, $a \in A$ and $x + a \in \mathbb N^k$ (used without proof in Leroux, 2010, Section 9).
- Prove that, given $s, s' \in \mathbb N^k$, a finite $A \subseteq \mathbb Z^k$ and a word $\sigma \in A^*$, it is decidable whether $\sigma$ labels a run of $(s, A)$ from $s$ to $s'$ (used without proof in Leroux, 2010, Section 9, algorithm, lines 4–6).

## Sources

- J. Esparza and M. Nielsen, "Decidability issues for Petri nets – a survey", BRICS Report Series RS-94-8, Aarhus University, 1994, <https://arxiv.org/abs/2411.01592>, Section 3, paragraph "Reachability" (Mayr's proof of 1981, Kosaraju's simplification, and the book-length account of the proof).
- J. Esparza, "Decidability and complexity of Petri net problems – an introduction", in *Lectures on Petri Nets I: Basic Models*, Lecture Notes in Computer Science 1491, Springer, 1998, pp. 374–428, <https://archive.model.in.tum.de/um/bibdb/esparza/course.pdf>, Section 8 (decidability by Mayr and Kosaraju and the gap to the exponential-space lower bound).
- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Section 3.2.3, paragraph "Reachability": Theorem 3.2.24 and the algorithm of two semi-decision procedures after it, pp. 65–66.
- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Corollary 8.4 and the algorithm in Section 9.
