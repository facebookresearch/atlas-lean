# Second-kind Dickson product over paired squares

**Theorem (Bluher, Theorem 6.1(iv), second-kind identity).** Let $q$ be an odd prime power and let $\chi$ be the quadratic character of $\mathbb F_q$, with values in $\{0,1,-1\}$ and $\chi(0)=0$. Set $\varepsilon=\chi(-1)$ and $m=(q-\varepsilon)/4$, using $\varepsilon$ as an integer sign. If $E_{m-1}$ is the second-kind Dickson polynomial of index $m-1$ at parameter one, then in $\mathbb F_q[X]$,

$$E_{m-1}(X)=\prod_{\substack{a\in\mathbb F_q\\\chi(2-a)=\chi(2+a)=1}}(X-a).$$

The empty product is one.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Dickson polynomials with a kind and a parameter](recurrence.md)

## Expansion

Identify the set cut out by $\chi(2-a)=\chi(2+a)=1$ with the image of the roots of unity $u\in\overline{\mathbb F}_q$ satisfying $u^{2m}=1$ and $u\ne\pm1$ under $u\mapsto u+u^{-1}$. For $m>1$, establish the second-kind evaluation

$$E_{m-1}(u+u^{-1})=\frac{u^m-u^{-m}}{u-u^{-1}}$$

at these points to show that the images are roots of $E_{m-1}$. For $m=1$ the image is empty and $E_0=1$.

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §6, Theorem 6.1(iv), as used in §9, proof of Theorem 9.3(i), p. 24, and restated in §10, p. 25. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
