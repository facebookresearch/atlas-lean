# First-kind Dickson product over paired nonsquares

**Theorem (Bluher, Theorem 6.1(iv), first-kind identity).** Let $q$ be an odd prime power and let $\chi$ be the quadratic character of $\mathbb F_q$, with values in $\{0,1,-1\}$ and $\chi(0)=0$. Set $\varepsilon=\chi(-1)$ and $m=(q-\varepsilon)/4$, using $\varepsilon$ as an integer sign. If $D_m$ is the first-kind Dickson polynomial of index $m$ at parameter one, then in $\mathbb F_q[X]$,

$$D_m(X)=\prod_{\substack{a\in\mathbb F_q\\\chi(2-a)=\chi(2+a)=-1}}(X-a).$$

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Dickson polynomials with a kind and a parameter](recurrence.md)

## Proof depends on

- [Evaluating a first-kind Dickson polynomial on an inverse pair](inverse-pair.md)

## Expansion

Identify the set cut out by $\chi(2-a)=\chi(2+a)=-1$ with the image of the roots of unity $u$ satisfying $u^{2m}=-1$ in $\overline{\mathbb F}_q$ under $u\mapsto u+u^{-1}$. Then apply the inverse-pair formula $D_m(u+u^{-1})=u^m+u^{-m}$ to show that these images are roots of $D_m$.

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §6, Theorem 6.1(iv), as used in §9, proof of Theorem 9.3(i), p. 24, and restated in §10, p. 25. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
