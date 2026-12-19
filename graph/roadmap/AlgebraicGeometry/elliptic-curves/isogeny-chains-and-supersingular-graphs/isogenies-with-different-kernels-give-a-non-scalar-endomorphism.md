# Two isogenies of degree ℓ^n with different kernels give a non-scalar endomorphism

For $p\equiv1\pmod{12}$, two cyclic isogenies of degree $\ell^n$ with different kernels between two supersingular curves give an endomorphism of degree $\ell^{2n}$ of the first curve that is not a scalar multiplication.

Let $p$ be a prime with $p\equiv1\pmod{12}$, $\ell\ne p$ a prime, $n\ge1$, and $\bar{\mathbb{F}}_p$ an algebraic closure of $\mathbb{F}_p$; all curves and isogenies are over $\bar{\mathbb{F}}_p$. Let $E_1$ be a [supersingular](../supersingular-elliptic-curves/is-supersingular.md) elliptic curve, $E_2$ an elliptic curve, and $f_1,f_2\colon E_1\to E_2$ [cyclic](cyclic-isogeny.md) isogenies of degree $\ell^n$ with $\ker f_1\ne\ker f_2$. Then $\alpha=\hat f_2\circ f_1$ is an endomorphism of $E_1$ of degree $\ell^{2n}$, where $\hat f_2$ is the [dual](../isogenies-of-elliptic-curves/dual-isogeny.md) of $f_2$, and $\alpha\ne\pm[\ell^n]$; since $\operatorname{Aut}(E_1)=\{\pm1\}$, $\alpha$ is not an automorphism composed with $[\ell^n]$.

This is the step of the proof of Charles, Goren and Lauter's Theorem 1 that turns a solution of their Problem 1 into a solution of their Problem 2.

## Proof sketch

$\deg\alpha=\deg\hat f_2\deg f_1=\ell^{2n}$. If $\alpha=[m]$, then $m^2=\ell^{2n}$, so $m=\pm\ell^n$; composing with $f_2$ and using $f_2\circ\hat f_2=[\ell^n]$ gives $[\ell^n]\circ f_1=[\pm\ell^n]\circ f_2$, so $[\ell^n]\circ(f_1\mp f_2)=0$, and by the nonzero-composite property for elliptic-curve isogenies, $f_1=\pm f_2$, whose kernels agree, a contradiction. The hypothesis is on kernels, not maps. The degree test rules out any other integer scalar; the congruence is only needed to identify all automorphisms with $\pm1$.

Charles, Goren and Lauter, in the proof of their Theorem 1, write the endomorphism as $\phi_1\circ\hat\phi_2$ and call it an endomorphism of $E_1$; that composite is an endomorphism of $E_2$, and $\hat\phi_2\circ\phi_1$ is the endomorphism of $E_1$. They state their results for supersingular curves over $\mathbb{F}_{p^2}$ with the graph of isomorphism classes over $\bar{\mathbb{F}}_p$; this page states them for maps over $\bar{\mathbb{F}}_p$, which is what their proof uses. Equality of $j$-invariants guarantees an isomorphism over $\bar{\mathbb{F}}_p$, not necessarily over $\mathbb{F}_{p^2}$. For chains, use the [chain–kernel correspondence](cyclic-isogenies-correspond-to-non-backtracking-chains.md) (Proposition 1) first to supply different kernels.

## Depends on

- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)
- [Cyclic isogeny](cyclic-isogeny.md)
- [Existence and uniqueness of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)

## Proof depends on

- [The composite of nonzero isogenies is nonzero](../isogenies-of-elliptic-curves/comp-ne-zero.md)
- [Degrees of isogenies multiply under composition](../isogenies-of-elliptic-curves/degree-is-multiplicative.md)
- [Multiplication by m has degree m squared](../isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md)
- [Supersingular curves have only the automorphisms plus or minus one when p is 1 mod 12](../supersingular-elliptic-curves/supersingular-automorphisms-when-p-is-one-mod-twelve.md)

## Sources

- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Problems 1 and 2, Theorem 1 and its proof, and the opening of Section 5.3.3, which restates this step.
