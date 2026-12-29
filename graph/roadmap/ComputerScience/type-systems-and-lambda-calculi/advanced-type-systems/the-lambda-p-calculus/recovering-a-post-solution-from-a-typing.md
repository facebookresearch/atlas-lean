# Recovering a Post solution from a typing of Dowek's term

Let $D=\{(u_1,v_1),\ldots,(u_n,v_n)\}$ be a Post correspondence instance over $\{A,B\}$. Suppose some well-formed extension $\Gamma_0\Delta$ of the [encoding context](huets-encoding-of-binary-words-in-lambda-pi.md) has a λΠ [object](objects-in-the-lambda-pi-calculus.md) whose erasure is [Dowek's term](doweks-pure-term-for-post-correspondence.md) $N_D$. No result type is prescribed.

Then $D$ has a solution: there are $p>0$ and indices $i_1,\ldots,i_p$ in $\{1,\ldots,n\}$, with repetitions allowed, such that $u_{i_1}\cdots u_{i_p}=v_{i_1}\cdots v_{i_p}$.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Objects in the λΠ-calculus](objects-in-the-lambda-pi-calculus.md)
- [Erasure of λΠ objects and typability of pure terms](objects-and-erasure-in-lambda-pi.md)
- [Huet's encoding of binary words in λΠ](huets-encoding-of-binary-words-in-lambda-pi.md)
- [Dowek's pure term for Post correspondence](doweks-pure-term-for-post-correspondence.md)
- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

- [Three equations forced by a typing of Dowek's term](three-equations-forced-by-a-typing.md)
- [Normal forms tested by identity arguments in λΠ](normal-forms-tested-by-identity-arguments.md)
- [Post solutions as β-convertibility of word encodings](post-solutions-as-beta-convertibility.md)
- [Pure type systems and the calculus of constructions](../pure-type-systems-and-the-calculus-of.md)
- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Expansion

Track the context of the term $\delta$ in the three equations. Proposition 6 states the identity test in $\Gamma_0$ itself, whereas the definition of typability following Definition 3 allows an extension. Supply the context argument needed to apply the normal-form analysis in the forward direction of Theorem 2.

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §2, p. 3, paragraph after Definition 3; §4, Proposition 6 and the forward direction in the proof of Theorem 2, pp. 5–6.
