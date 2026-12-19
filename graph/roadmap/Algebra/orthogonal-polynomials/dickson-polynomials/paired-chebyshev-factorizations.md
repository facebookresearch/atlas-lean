# Paired Chebyshev factorizations from Dickson rescaling

Let $q$ be an odd prime power, and let $\chi:\mathbb F_q\to\{0,1,-1\}$ be the quadratic character, equal to zero at zero. Set $\varepsilon=\chi(-1)$ and $\nu=\chi(2)$, viewed as integer signs, and $m=(q-\varepsilon)/4$. For $s\in\{1,-1\}$ write

$$B_s=\{b\in\mathbb F_q:\chi(1-b)=\chi(1+b)=s\}.$$

Use the classical Chebyshev polynomials $T_j,U_j$, with $T_0=U_0=1$, $T_1=X$ and $U_1=2X$. They are obtained from the parameter-one Dickson polynomials $D_j,E_j$ of the first and second kinds by $T_j(X)=D_j(2X)/2$ and $U_j(X)=E_j(2X)$. In $\mathbb F_q[X]$ the paired factorizations are

$$T_m(X)=2^{m-1}\prod_{b\in B_{-\nu}}(X-b),\qquad U_{m-1}(X)=2^{m-1}\prod_{b\in B_{\nu}}(X-b).$$

An empty product is one.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Rescaling the first-kind Chebyshev polynomial gives the first-kind Dickson polynomial](first-kind-rescaling.md), for the normalization of $T_m$ relative to the first-kind polynomial.
- [Rescaling the second-kind Chebyshev polynomial gives the second-kind Dickson polynomial](second-kind-rescaling.md), for the normalization of $U_{m-1}$ relative to the second-kind polynomial.

## Proof depends on

- [Rescaling the first-kind Chebyshev polynomial gives the first-kind Dickson polynomial](first-kind-rescaling.md)
- [Rescaling the second-kind Chebyshev polynomial gives the second-kind Dickson polynomial](second-kind-rescaling.md)

Bluher’s Theorem 6.1(iv) gives the roots before rescaling: the Dickson factors use the characters of $2-b$ and $2+b$.
- [First-kind Dickson product over paired nonsquares](first-kind-product-paired-nonsquares.md)
- [Second-kind Dickson product over paired squares](second-kind-product-paired-squares.md)
- [Halving rescales paired quadratic-character conditions](halving-paired-character-sets.md)

## Expansion


The two Dickson product formulas and the halving map isolate the inputs to the rescaling argument in Bluher’s Theorem 9.3(i). Expand the proof dependencies for the Dickson products in Theorem 6.1(iv), then combine them with the character-set calculation and the two polynomial rescalings.

## Sources

- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §1, equation (1), p. 2; §6, equation (28) and Theorem 6.1(iv), pp. 13–14; §9, equation (44), p. 22, and Theorem 9.3(i), p. 24. Published in *Finite Fields and Their Applications* 76 (2021), article 101899.
