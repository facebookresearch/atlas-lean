# Separators and inductive invariants of a vector addition system

Let $\mathcal{V} = (\Sigma, n, \delta)$ be a [vector addition system](labelled-vector-addition-systems.md).

- A pair $(S, S')$ of sets of configurations is a *separator* if no $s \in S$ and $s' \in S'$ satisfy $s \xrightarrow{*} s'$. Its *domain* is $\mathbb{N}^n \setminus (S \cup S')$, and it is *complete* if its domain is empty. Pairs are ordered by $(S_0, S_0') \subseteq (S, S')$ if $S_0 \subseteq S$ and $S_0' \subseteq S'$.
- For an action $a$, $\mathrm{post}_a(S) = \{s' \in \mathbb{N}^n \mid s \xrightarrow{a} s' \text{ for some } s \in S\}$ and $\mathrm{pre}_a(S') = \{s \in \mathbb{N}^n \mid s \xrightarrow{a} s' \text{ for some } s' \in S'\}$. A set $S$ of configurations is a *forward invariant* if $\mathrm{post}_a(S) \subseteq S$ for every action $a$, and a set $S'$ is a *backward invariant* if $\mathrm{pre}_a(S') \subseteq S'$ for every action $a$.
- A *Presburger set* is a set of configurations definable in Presburger arithmetic, the first-order theory of $(\mathbb{N}, +, \le)$, and a *Presburger separator* is a separator $(S, S')$ of two Presburger sets.

A pair $(S, S')$ is a complete separator if and only if it is a partition of $\mathbb{N}^n$ into a forward invariant $S$ and a backward invariant $S'$. A pair $(S, S')$ is a separator if and only if $\mathrm{post}^*(S) \cap S' = \emptyset$, and if and only if $S \cap \mathrm{pre}^*(S') = \emptyset$.

## Depends on

- [Vector addition systems with labelled actions](labelled-vector-addition-systems.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](../semilinear-sets-are-the-presburger-definable-sets.md)

## Proof depends on

None.

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Section 8: separators, their domains, complete separators, $\mathrm{post}_a$ and $\mathrm{pre}_a$, forward and backward invariants and the characterization of complete separators, and Remark 8.1, p. 19; Section 4, Presburger sets, p. 10.
