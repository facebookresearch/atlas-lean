# Post solutions as β-convertibility of word encodings

Let $D=\{(u_1,v_1),\ldots,(u_n,v_n)\}$ be a Post correspondence instance over $\{A,B\}$. Fix a nonempty sequence $i_1,\ldots,i_p$ of indices in $\{1,\ldots,n\}$, allowing repetitions.

This sequence is a [solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md), meaning $u_{i_1}\cdots u_{i_p}=v_{i_1}\cdots v_{i_p}$, if and only if the following two terms are β-convertible in the [encoding context](huets-encoding-of-binary-words-in-lambda-pi.md) $\Gamma_0$ of λΠ:

$$
\widehat{u_{i_1}}\,(\cdots(\widehat{u_{i_p}}\,c)\cdots)
=_\beta
\widehat{v_{i_1}}\,(\cdots(\widehat{v_{i_p}}\,c)\cdots).
$$

Here each hat denotes Huet's encoding of a binary word as a function $T\to T$, and $c:T$ is the same variable on both sides.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Huet's encoding of binary words in λΠ](huets-encoding-of-binary-words-in-lambda-pi.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §3, Definition 4, and §4, Definition 5 and Proposition 3, p. 4.
