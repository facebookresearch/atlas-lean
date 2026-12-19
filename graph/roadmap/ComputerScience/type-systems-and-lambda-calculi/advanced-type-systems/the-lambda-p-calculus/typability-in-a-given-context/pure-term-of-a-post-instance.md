# The pure λ-term of a Post instance

Let $(\varphi_j,\psi_j)$, $1\le j\le n$, enumerate the word pairs of a Post instance over $\{A,B\}$. In the notation of the fixed context $\Gamma_0$, set $I=\lambda y.\,y$ and $K_d=\lambda y.\,d$. Dowek associates to the instance the following pure term, with $f,g,h,y$ fresh for the context:

$$
\begin{aligned}
\lambda f.\,\lambda g.\,\lambda h.\;f\;&(g\,\underbrace{a\,\cdots\,a}_{n})\\
 &(h\,(g\,\widetilde{\varphi_1}\cdots\widetilde{\varphi_n}))\\
 &(h\,(g\,\widetilde{\psi_1}\cdots\widetilde{\psi_n}))\\
 &(F\,c\,(g\,\underbrace{I\,\cdots\,I}_{n}))\\
 &(F\,d\,(g\,\underbrace{K_d\,\cdots\,K_d}_{n})).
\end{aligned}
$$

Application associates to the left: the five parenthesized terms are arguments of $f$. Each $\widetilde w$ is the content of the typed encoding of the word $w$.

## Depends on

- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [Huet’s encoding of binary words](huet-word-encoding.md)
- [The λΠ-context for the Post construction](context-for-the-post-construction.md)
- [Named, de Bruijn and locally nameless lambda terms](../../../syntax-with-binders/named-de-bruijn-and-locally-nameless-lambda-terms.md)

## Proof depends on

None.

## Sources

- Gilles Dowek, “The undecidability of typability in the Lambda-Pi-calculus,” *Typed Lambda Calculi and Applications* (1993), pp. 139–145, [published paper](https://doi.org/10.1007/BFb0037103), [author’s text](https://arxiv.org/pdf/2306.07599v1), §4, construction at the start of the proof of Theorem 2; §3, Definition 4.
