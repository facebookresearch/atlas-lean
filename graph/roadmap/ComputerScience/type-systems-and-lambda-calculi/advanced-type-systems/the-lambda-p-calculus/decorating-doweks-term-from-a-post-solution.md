# Decorating Dowek's term from a Post solution

Let $D=\{(u_1,v_1),\ldots,(u_n,v_n)\}$ be a binary Post correspondence instance with a [solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) $i_1,\ldots,i_p$: the indices lie in $\{1,\ldots,n\}$, $p>0$, and $u_{i_1}\cdots u_{i_p}=v_{i_1}\cdots v_{i_p}$.
Use the [encoding context](huets-encoding-of-binary-words-in-lambda-pi.md) $\Gamma_0$ of λΠ and put $U=T\to T$.

In [Dowek's term](doweks-pure-term-for-post-correspondence.md) $N_D$, give the three outer binders the following types, where $a^p c$ means $p$ nested applications of $a$ to $c$:

$$
\begin{aligned}
f & : P\,(a^p c)\to T\to T\to T\to T\to T,\\
g & : \Pi x_1{:}U.\,\cdots\Pi x_n{:}U.\,P\,(x_{i_1}(\cdots(x_{i_p}\,c)\cdots)),\\
h & : P\,(\widehat{u_{i_1}}(\cdots(\widehat{u_{i_p}}\,c)\cdots))\to T.
\end{aligned}
$$

Here the hats denote typed word encodings. Annotate every remaining λ-binder of $N_D$ with $T$. The resulting term is an [object](objects-in-the-lambda-pi-calculus.md) in $\Gamma_0$ itself and has erasure $N_D$.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Objects in the λΠ-calculus](objects-in-the-lambda-pi-calculus.md)
- [Erasure of λΠ objects and typability of pure terms](objects-and-erasure-in-lambda-pi.md)
- [Huet's encoding of binary words in λΠ](huets-encoding-of-binary-words-in-lambda-pi.md)
- [Dowek's pure term for Post correspondence](doweks-pure-term-for-post-correspondence.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [PCP solution](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)

## Proof depends on

- [Post solutions as β-convertibility of word encodings](post-solutions-as-beta-convertibility.md)

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §4, proof of Theorem 2, p. 6, converse direction and the displayed types of $f,g,h$.
