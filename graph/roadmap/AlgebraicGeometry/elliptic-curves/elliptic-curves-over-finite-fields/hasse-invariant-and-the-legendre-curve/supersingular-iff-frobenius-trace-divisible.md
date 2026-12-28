# Supersingularity and divisibility of the Frobenius trace

Let $q=p^r$ with $p$ prime and $r\ge1$, and let $E$ be an elliptic curve over
$\mathbb F_q$. Write $a_q=q+1-\#E(\mathbb F_q)$ for its integer Frobenius trace.
Then $p\mid a_q$ if and only if $E$ is supersingular over $\overline{\mathbb F}_p$,
that is, $E(\overline{\mathbb F}_p)$ has no nonidentity point killed by $p$.
The criterion concerns geometric torsion, not just $p$-torsion in $E(\mathbb F_q)$.

## Proof sketch

Compute isogeny degrees and kernels over $\overline{\mathbb F}_p$. Write
$F\colon E\to E^{(p)}$ for the relative $p$-power Frobenius and $\pi$ for the
$q$-power Frobenius. The latter is an endomorphism because $E^{(q)}=E$ over
$\mathbb F_q$. Taking the identity as the separable factor in the Frobenius
factorization gives $\deg\pi=\deg_i\pi=q$ and $\deg_i F=p$. The coordinate
formula shows that $\pi$ is injective on geometric points and that its fixed
points are exactly the $\mathbb F_q$-points: the affine coordinates are fixed
by $q$th powering precisely when they belong to $\mathbb F_q$, and the point
at infinity is rational.

If a nonzero isogeny out of $E$ is inseparable, its Frobenius factorization
has exponent $n\ge1$. The $p^n$-power map is the composite of $F$ with the
$p^{n-1}$-power map out of $E^{(p)}$, by the coordinate formula. Thus two
nonzero inseparable endomorphisms of $E$ can be written $u\circ F$ and $v\circ F$ with
$u,v\colon E^{(p)}\to E$. Their pointwise sum is $(u+v)\circ F$, where $u+v$
is an isogeny. If the sum is nonzero, then $u+v$ is nonzero and the
inseparable degree of the sum is $p\deg_i(u+v)>1$.

The difference $[1]-\pi$ is an isogeny (use $[-1]\circ\pi$ and pointwise
addition), and it is nonzero because $\deg[1]=1$ and $\deg\pi=q>1$. If it
were inseparable, its sum with $\pi$ would be a nonzero inseparable isogeny
by the common factorization just proved. This sum is $[1]$, which is
separable. Hence $[1]-\pi$ is separable. Its kernel is $E(\mathbb F_q)$, so
its degree is $\#E(\mathbb F_q)$. By the dual-isogeny identities and additivity
of duality,

$$
[\deg([1]-\pi)] = ([1]-\widehat\pi)\circ([1]-\pi)
= [1+q] - \pi - \widehat\pi.
$$

Thus $\pi+\widehat\pi=[a_q]$. Since $\pi\circ\widehat\pi=[q]$ and $\pi$ is
injective on geometric points, $\ker\widehat\pi$ on those points is exactly the
subgroup killed by $q$. If $p\mid a_q$, any point killed by $p$ is killed by
both $\widehat\pi$ and $[a_q]$, hence by $\pi$, so it is the identity.

Conversely, if $E$ is supersingular, its geometric $q$-torsion is trivial.
The kernel-degree formula gives $\deg_s\widehat\pi=1$, so the dual is purely
inseparable of degree $q>1$. Both $\pi$ and $\widehat\pi$ therefore factor
through $F$, and so does their sum $[a_q]$. If $a_q=0$, then $p\mid a_q$
trivially. Otherwise $[a_q]$ is nonzero and thus inseparable by the common
factorization argument. The separability criterion for multiplication by a
nonzero integer now gives $p\mid a_q$.

## Depends on

- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)
- [Supersingular elliptic curves](../supersingular-elliptic-curves/is-supersingular.md)

## Proof depends on

- [Isogeny of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for the degree, kernel and multiplication-map conventions
- [Frobenius factorization of an isogeny](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md), for the coordinate maps and for factoring off the first relative Frobenius
- [Degrees of isogenies multiply under composition](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-is-multiplicative.md), for inseparable degrees of composites of nonzero isogenies
- [Multiplication by m has degree m squared](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md), for nonzeroness when $m\ne0$
- [Multiplication by m is separable exactly when the characteristic does not divide m](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/separability-of-multiplication-by-m.md), for the separability criterion when $m\ne0$
- [The kernel of a nonzero isogeny has order its separable degree](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [Existence and uniqueness of the dual isogeny](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md)
- [Composition, sum and double-dual rules for dual isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md)
- [Supersingular curves have trivial prime-power torsion](../supersingular-elliptic-curves/pow-torsion.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012), [author's extended and corrected Chapter 9, version 2.0](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf), Theorem 9.11.2(1)–(2) and Definition 9.11.3, p. 189.
- Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009), [published book](https://doi.org/10.1007/978-0-387-09494-6), Proposition II.2.11 and Corollary II.2.12, pp. 25–27, and Example III.4.6, p. 70, for Frobenius and its fixed points; Theorem V.3.1(a)(i)–(ii), pp. 144–145, and the trace–dual argument in the proof of Theorem V.4.1(a), p. 150. Corollary III.5.5, p. 79, gives an alternative separability argument.
