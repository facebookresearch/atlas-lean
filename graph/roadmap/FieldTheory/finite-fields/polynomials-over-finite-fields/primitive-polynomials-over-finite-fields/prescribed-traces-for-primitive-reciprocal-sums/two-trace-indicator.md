# An additive-character test for both prescribed traces

Let $K=\mathbb F_{q^n}$, $k=\mathbb F_q$ and $T=\operatorname{Tr}_{K/k}$. Fix $a,b\in k$. Let $p$ be the characteristic of $k$, let $\lambda(c)=\exp\bigl(2\pi i\operatorname{Tr}_{k/\mathbb F_p}(c)/p\bigr)$ be the canonical additive character of $k$, and let $\widehat\lambda=\lambda\circ T$ be its lift to $K$. For $\xi\in K^\times$ put

$$L(\xi)=\frac{1}{q^2}\sum_{u,v\in k}\lambda(-ua-vb)\,\widehat\lambda(u\xi+v\xi^{-1}).$$

Then $L(\xi)=1$ if $T(\xi)=a$ and $T(\xi^{-1})=b$; it is zero if either equality fails. Both character parameters range over the **base** field, and the normalization is by $q^2$, not by $q^{2n}$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Trace of an element of a commutative algebra](../../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md), for the field trace as the trace of multiplication, a linear map over the base field.
- [Discrete Fourier transform on a finite abelian group](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-fun.md)

## Proof depends on

- [Fourier inversion on a finite abelian group](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)
- [Discrete Fourier transform on a finite abelian group](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-fun.md)
- [Trace of an element of a commutative algebra](../../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md), for the base-field linearity of the trace.

## Expansion

Use linearity of the relative trace to separate the sums in $u$ and $v$. Each sum tests one equality by additive-character orthogonality. The field-indexed realization of the additive characters by multiples of the canonical character supplies the normalization.

## Sources

- A. R. Booker, S. D. Cohen, N. Leong and T. Trudgian, [*Primitive elements with prescribed traces*](https://arxiv.org/pdf/2112.10268v2), arXiv:2112.10268v2 (27 March 2022), §2, p. 3, displayed definition of $L(\xi)$ and its two prescribed-trace conditions. Published in *Finite Fields and Their Applications* 84 (2022), 102094.
