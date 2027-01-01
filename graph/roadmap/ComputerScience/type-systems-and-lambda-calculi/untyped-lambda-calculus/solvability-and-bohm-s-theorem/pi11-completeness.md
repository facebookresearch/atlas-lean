# Π¹₁ predicates and computable many-one completeness

**Definition.** A predicate $P$ of a natural number is $\Pi^1_1$ if it can be written as $P(n)\iff\forall f\,\varphi(n,f)$, where $f$ ranges over all total functions $\mathbb N\to\mathbb N$ and $\varphi$ is arithmetical in $f$: its quantifiers range only over natural numbers, it may use values of $f$, and it has no other function or set parameters. A subset of $\mathbb N$ is $\Pi^1_1$ if its membership predicate is. A universal set quantifier can be used instead by coding functions by their graphs, or sets by their characteristic functions.

For sets $A,B\subseteq\mathbb N$, a computable many-one reduction from $A$ to $B$ is a total computable function $g:\mathbb N\to\mathbb N$ such that $n\in A$ if and only if $g(n)\in B$ for every $n\in\mathbb N$. A set $B$ is $\Pi^1_1$-complete if it is $\Pi^1_1$ and every $\Pi^1_1$ set has a computable many-one reduction to it.

## Remarks

Section 8 uses the recursive finite-prefix normal form. Fix an effective coding of finite sequences of natural numbers. For a total function $f:\mathbb N\to\mathbb N$, write $\bar f(m)$ for the code of its first $m$ values, with $\bar f(0)$ the code of the empty sequence. For every $\Pi^1_1$ predicate $P$ there is a recursive binary predicate $R$ on natural numbers such that, for every $n\in\mathbb N$,

$$
P(n)\iff \forall f:\mathbb N\to\mathbb N\;\exists m\in\mathbb N\;R(\bar f(m),n).
$$

The reverse implication for the characterization holds because the matrix after the universal function quantifier is arithmetical.

## Sources

- Benedetto Intrigila and Richard Statman, *Solution of a Problem of Barendregt on Sensible λ-Theories*, Logical Methods in Computer Science 2(4), paper 5 (2006), <https://doi.org/10.2168/LMCS-2(4:5)2006>; Section 8, the normal-form display preceding Theorem 8.1 and the use of computable reductions in Corollary 8.7. See the [arXiv v2 PDF](https://arxiv.org/pdf/cs/0609080v2).
