# Non-recurrence of computable marked b-trees is Π¹₁-complete

A marked b-tree is a pair $(T,\mu)$ in which $T$ is a prefix-closed set of finite lists of natural numbers, there is a bound $k\in\mathbb N$ such that every entry of every list in $T$ is at most $k$, and $\mu:T\to\{0,1\}$ marks exactly the nodes with value $1$. The bound is on the entries, not on the lengths of the lists. The pair is computable if a program computes a total function on all finite lists with value $0$ off $T$, $1$ on marked nodes of $T$, and $2$ on unmarked nodes of $T$.

An infinite branch is a function $f:\mathbb N\to\mathbb N$ all of whose finite prefixes $f\upharpoonright n$ lie in $T$, where $f\upharpoonright n$ is the prefix of length $n$. The marked tree is non-recurring if every infinite branch has only finitely many marked prefixes. A tree without infinite branches satisfies this condition vacuously.

**Theorem.** Non-recurrence of computable marked b-trees, presented by program indices for the three-valued coding function, is $\Pi^1_1$-complete under computable many-one reductions.

## Depends on

- [The first universal level of the analytical hierarchy](analytical-hierarchy-pi11.md)

## Proof sketch

For membership, quantify over all functions $f:\mathbb N\to\mathbb N$. If all prefixes of $f$ have nonzero code, require that there be a natural number $N$ such that no prefix of length $n\ge N$ has code $1$. The validity conditions on the code, including existence of a common bound $k$, are arithmetical. The hardness result is Harel’s marked-tree theorem. It is the placement of marks, not just the existence of an infinite branch, that the decision problem tests.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque, and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), Article 109 (PODS 2025), <https://doi.org/10.1145/3725246>. See [Appendix A.1, p. 18, Definition 37 and Lemma 38](https://arxiv.org/pdf/2505.16551v1#page=18).
- David Harel, “Effective transformations on infinite trees, with applications to high undecidability, dominoes, and fairness,” *Journal of the ACM* 33(1), 224–248 (1986), <https://doi.org/10.1145/4904.4993>, Corollary 5.3 as cited in Lemma 38.
- Used in the proof: [Harel’s marked-tree theorem](https://doi.org/10.1145/4904.4993), Corollary 5.3, in the non-recurrence form stated as Lemma 38 in the source below.
