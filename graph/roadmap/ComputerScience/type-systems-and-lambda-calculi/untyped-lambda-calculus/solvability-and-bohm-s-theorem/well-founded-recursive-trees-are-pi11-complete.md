# Well-foundedness of recursive trees is Π¹₁-complete

Fix an effective coding of finite sequences of natural numbers and a standard effective indexing of partial computable programs that permits computable specialization of numerical parameters. A tree is a set of finite sequences closed under taking initial segments; the empty tree is allowed. It is well founded if there is no total function $f:\mathbb N\to\mathbb N$ all of whose finite initial segments belong to the tree.

An index represents a recursive tree if its program halts on every finite-sequence code with output $0$ or $1$, and the sequences on whose codes it outputs $1$ form a tree. The behavior on numbers that are not sequence codes is irrelevant.

**Theorem.** The set of indices representing well-founded recursive trees is $\Pi^1_1$-complete under computable many-one reductions. An index that does not represent a recursive tree is outside this set.

## Depends on

- [Π¹₁ predicates and computable many-one completeness](pi11-completeness.md)

## Proof depends on

- The recursive finite-prefix normal form in Section 8 of the cited paper and effective specialization of a membership program in its numerical parameter.

## Proof sketch

Being an index of a recursive tree is an arithmetical condition. Well-foundedness adds a universal quantifier over total functions, asserting that each function has a finite initial segment outside the tree. The remaining matrix is arithmetical.

For hardness, let $P(n)$ be a $\Pi^1_1$ predicate, with recursive finite-prefix predicate $R$ as in Section 8. For each $n\in\mathbb N$ put a finite sequence $s$ in $T_n$ just when no strict initial segment $t$ of $s$ has $R(\ulcorner t\urcorner,n)$, where $\ulcorner t\urcorner$ denotes the sequence code of $t$. Membership is decidable uniformly in $n$ by checking the finitely many strict initial segments, and is preserved by taking initial segments. A total function $f:\mathbb N\to\mathbb N$ is a branch of $T_n$ exactly when none of its finite initial segments satisfies $R$ with parameter $n$. Indeed, if one does, the next longer initial segment is outside $T_n$. Thus $T_n$ is well founded exactly when $P(n)$ holds. Specializing the decision program at $n$ gives the many-one reduction.

## Sources

- Benedetto Intrigila and Richard Statman, *Solution of a Problem of Barendregt on Sensible λ-Theories*, Logical Methods in Computer Science 2(4), paper 5 (2006), <https://doi.org/10.2168/LMCS-2(4:5)2006>; Section 8, the unsecured-sequence construction and Theorem 8.1, which refers to Rogers, Chapter 16, Theorem 20. See the [arXiv v2 PDF](https://arxiv.org/pdf/cs/0609080v2).
