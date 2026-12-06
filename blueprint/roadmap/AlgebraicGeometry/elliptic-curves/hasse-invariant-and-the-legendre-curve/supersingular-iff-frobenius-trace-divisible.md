# Supersingularity and divisibility of the Frobenius trace

Let $q=p^r$ with $p$ prime and $r\ge1$, and let $E$ be an elliptic curve over
$\mathbb F_q$. Write $a_q=q+1-\#E(\mathbb F_q)$ for its integer Frobenius trace.
Then $p\mid a_q$ if and only if $E$ is supersingular over $\overline{\mathbb F}_p$,
that is, $E(\overline{\mathbb F}_p)$ has no nonidentity point killed by $p$.
The criterion concerns geometric torsion, not just $p$-torsion in $E(\mathbb F_q)$.

## Proof sketch

Let $\pi$ be the $q$-power Frobenius. It has degree $q$, is bijective on geometric
points, and has zero differential. The differential of $[1]-\pi$ at the origin is
the identity, so $[1]-\pi$ is separable. Its geometric kernel is $E(\mathbb F_q)$,
so its degree is $\#E(\mathbb F_q)$. By the dual-isogeny identities and additivity
of duality,

$$
[\deg([1]-\pi)] = ([1]-\widehat\pi)\circ([1]-\pi)
= [1+q] - \pi - \widehat\pi.
$$

Thus $\widehat\pi=[a_q]-\pi$, with differential at the origin equal to multiplication
by the image of $a_q$ in characteristic $p$. For a nonzero isogeny this differential
is nonzero exactly when the isogeny is separable: translation identifies its
rank at every geometric point with its rank at the origin, and separability of
the function-field extension is equivalent to a nonzero differential at the generic point.

Since $\pi\circ\widehat\pi=[q]$ and $\pi$ is injective on geometric points,
$\ker\widehat\pi$ on those points is exactly the subgroup killed by $q$. If $p\mid a_q$,
any point killed by $p$ is killed by both $\widehat\pi$ and $[a_q]$, hence by $\pi$,
so it is the identity. Conversely, if $E$ is supersingular, its geometric $q$-torsion
is trivial. The dual has degree $q>1$, so the kernel-degree formula rules out
separability. Its differential is then zero, which gives $p\mid a_q$.

## Depends on

- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)
- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)

## Proof depends on

- [Frobenius factorization of an isogeny](../isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md), for the degree and coordinate description of Frobenius
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [Existence and uniqueness of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)
- [Composition, sum and double-dual rules for dual isogenies](../isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md)
- [Supersingular curves have trivial prime-power torsion](../supersingular-elliptic-curves/pow-torsion.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012), [author's extended and corrected Chapter 9, version 2.0](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf), Theorem 9.11.2(1)–(2) and Definition 9.11.3, p. 189.
- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), [published book](https://doi.org/10.1007/978-0-387-09494-6), Corollary III.5.5, p. 79, and Theorem V.3.1(a)(i)–(ii), pp. 144–145; the trace–dual argument is also used on p. 150 in the proof of Theorem V.4.1(a).
