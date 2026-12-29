# Three equations forced by a typing of Dowek's term

Let $D=\{(u_1,v_1),\ldots,(u_n,v_n)\}$ be a binary Post correspondence instance. Use the full λΠ-calculus, the [encoding context](huets-encoding-of-binary-words-in-lambda-pi.md) $\Gamma_0$ and the typed word encodings $\widehat w$. Put $U=T\to T$, $I=\lambda y{:}T.\,y$ and $K_d=\lambda y{:}T.\,d$.

Suppose [Dowek's pure term](doweks-pure-term-for-post-correspondence.md) $N_D$ is [typable over](objects-and-erasure-in-lambda-pi.md) $\Gamma_0$. Then in some well-formed extension of $\Gamma_0$ there is a single term $\delta$ of type $\underbrace{U\to\cdots\to U\to}_{n}T$ satisfying all three equations:

$$
\begin{aligned}
\delta\,\widehat{u_1}\cdots\widehat{u_n} & =_\beta \delta\,\widehat{v_1}\cdots\widehat{v_n},\\
\delta\,I\cdots I & =_\beta c,\\
\delta\,K_d\cdots K_d & =_\beta d.
\end{aligned}
$$

Each application takes $n$ arguments, so for $n=0$ its value is just $\delta$.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Erasure of λΠ objects and typability of pure terms](objects-and-erasure-in-lambda-pi.md)
- [Huet's encoding of binary words in λΠ](huets-encoding-of-binary-words-in-lambda-pi.md)
- [Dowek's pure term for Post correspondence](doweks-pure-term-for-post-correspondence.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)

## Proof depends on

- [Subterms of λΠ objects](subterms-of-lambda-pi-objects.md)
- [The type forced by repeated application to a letter](type-forced-by-repeated-application.md)
- [Head symbols after application in λΠ](head-symbols-after-application-in-lambda-pi.md)
- [Pure type systems and the calculus of constructions](../pure-type-systems-and-the-calculus-of.md)
- [Beta reduction on pure type system pseudo-terms is confluent](../../calculus-of-constructions/beta-reduction-on-pure-type-system-pseudo-terms.md)

## Sources

- G. Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, 139–145, [arXiv:2306.07599v1](https://arxiv.org/abs/2306.07599v1), §4, proof of Theorem 2, pp. 5–6, from the type of $g$ through the three displayed equations for $\delta$.
