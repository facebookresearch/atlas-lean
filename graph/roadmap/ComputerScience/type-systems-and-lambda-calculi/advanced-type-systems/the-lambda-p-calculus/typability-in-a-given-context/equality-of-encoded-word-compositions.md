# Post solutions and equality of encoded words

Let $(\varphi_j,\psi_j)$, $1\le j\le n$, be the pairs of an instance of the Post correspondence problem over $\{A,B\}$. Fix a nonempty sequence $i_1,\ldots,i_p$ of indices in $\{1,\ldots,n\}$, with repetitions allowed. The concatenations $\varphi_{i_1}\cdots\varphi_{i_p}$ and $\psi_{i_1}\cdots\psi_{i_p}$ are equal if and only if, in the fixed context $\Gamma_0$,

$$
\widehat{\varphi_{i_1}}\bigl(\cdots(\widehat{\varphi_{i_p}}\,c)\cdots\bigr)
=_\beta
\widehat{\psi_{i_1}}\bigl(\cdots(\widehat{\psi_{i_p}}\,c)\cdots\bigr).
$$

Here each hat denotes Huet’s encoding of the indexed word, and $c:T$ is the same variable on both sides.

## Depends on

- [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [Huet’s encoding of binary words](huet-word-encoding.md)

## Proof depends on

- [Beta reduction on pure type system pseudo-terms is confluent](../../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §3, Definition 4, and §4, Proposition 3; §1 for conversion and normal forms.
