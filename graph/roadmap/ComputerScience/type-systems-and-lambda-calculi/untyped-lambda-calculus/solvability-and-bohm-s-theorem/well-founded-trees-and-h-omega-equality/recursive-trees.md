# Well-founded recursive trees of finite sequences

A tree $T$ on $\mathbb N$ is a set of finite sequences of natural numbers closed under initial segments.
It is recursive when membership of a sequence, given its effective code, is decidable. The entries
of a sequence range over all of $\mathbb N$; there is no finite branching assumption.

The tree is well founded if it has no infinite branch: there is no $f:\mathbb N\to\mathbb N$ all of
whose finite initial segments belong to $T$. For any finite sequence $s$, $T(s)$ is the subtree rooted
at $s$: its nodes are those $t\in T$ extending $s$, ordered by extension. An infinite branch there
continues $s$ within $T$ indefinitely. If $s\notin T$, the subtree is empty.

## Depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §8, pp. 12–13 (tree and well-foundedness), and p. 15 immediately before Theorem 8.5 (the subtree at any sequence).
