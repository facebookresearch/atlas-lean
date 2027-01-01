# Barendregt's encoding of subtree well-foundedness into Hω

Fix an effective coding $s\mapsto\ulcorner s\urcorner$ of finite sequences of natural numbers, and let $R$ be a recursive binary predicate on natural numbers. For each $n\in\mathbb N$, let $T_n$ be the tree of sequences $s$ for which no strict initial segment $t$ of $s$ satisfies $R(\ulcorner t\urcorner,n)$. Write $s^\frown t$ for concatenation, and define the subtree at $s$ by $T_n(s)=\{t:s^\frown t\in T_n\}$, so that it is empty when $s\notin T_n$. A subtree is well founded if it has no infinite branch. Write $\underline{k}$ for the Church numeral $\lambda f.\lambda x.f^k(x)$ of $k\in\mathbb N$, where $f^k$ is $k$-fold iteration and $f^0$ is the identity.

**Theorem.** There is a computable procedure which, given $n$, outputs codes of two closed untyped λ-terms $B_{0,n}$ and $B_{1,n}$ such that for every finite sequence $s$ of natural numbers,

$$
 B_{0,n}\underline{\ulcorner s\urcorner}=_\omega B_{1,n}\underline{\ulcorner s\urcorner}
 \quad\Longleftrightarrow\quad T_n(s)\text{ is well founded}.
$$

Here $=_\omega$ is equality in $\mathcal H\omega$, and juxtaposition is λ-term application.

## Depends on

- [Closed-term equality in the λ-theory Hω](closed-term-equality-in-h-omega.md)
- [Well-foundedness of recursive trees is Π¹₁-complete](well-founded-recursive-trees-are-pi11-complete.md), for the tree and branch conventions and the unsecured-sequence construction.

## Proof depends on

- [Fixed point theorem for the λ-calculus](../beta-reduction-and-confluence/fixed-point-theorem-for-the-lambda-calculus.md), using Turing's fixed-point combinator in the construction.
- Representation of recursive functions by λ-terms, the tree tests of Lemmas 8.2–8.3, and the numeral argument test of Lemma 8.4 of the cited paper.
- Ordinals of proofs (Section 6), η-equality of Böhm trees for provably equal terms (Section 7), existence of cascaded proofs (Proposition 7.5), and extraction of argument equalities from cascaded endpieces (Lemma 7.6) of the cited paper.

## Proof sketch

The construction uses the recursive membership test for $T_n$ to build a closed term that selects a continuation on a member and gives $\Omega$ on a nonmember. The strengthened test of Lemma 8.3 also controls the shape of reductions on a variable input. The two fixed-point terms are built with different passive numeral parameters, $\underline{0}$ and $\underline{1}$. The construction, including the membership test, is uniform in $n$.

For the forward construction of equality from well-foundedness, both terms are equal to $\Omega$ off the tree. At a node in the tree, equality at every immediate extension gives equality at the node by the numeral argument test and the ω-rule. Well-founded induction proves equality at the root of any well-founded subtree.

For the converse, use ordinal induction on a cascaded proof of the displayed equality. If the last inference is the ω-rule, the proof extracts equalities for each immediate extension with smaller proof ordinals, so each child subtree is well founded. In the conversion-only and nontrivial cascaded-endpiece cases, assuming $s$ belongs to the tree forces a comparison of recursive continuations whose Böhm trees are not η-equal. The contradiction in those cases does not require a claim that arbitrary ill-founded trees are detected by comparing the Böhm trees of the original two applied terms directly.

## Sources

- Benedetto Intrigila and Richard Statman, *Solution of a Problem of Barendregt on Sensible λ-Theories*, Logical Methods in Computer Science 2(4), paper 5 (2006), <https://doi.org/10.2168/LMCS-2(4:5)2006>; Section 8, Lemmas 8.2–8.4, the definitions of the two fixed-point terms, and Theorems 8.5 and 8.6; Sections 6–7 for the proof analysis. See the [arXiv v2 PDF](https://arxiv.org/pdf/cs/0609080v2).
