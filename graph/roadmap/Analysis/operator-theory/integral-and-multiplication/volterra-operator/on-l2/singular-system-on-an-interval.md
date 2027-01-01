# Singular system of Volterra integration on an interval

Let $T$ be integration from the left endpoint on the complex Hilbert space $L^2([a,b],dx)$, where $a<b$ and $L=b-a$. Its spectrum consists of zero alone, but its singular values are $2L/((2n+1)\pi)$ for $n=0,1,\ldots$. The distinction comes from the endpoints: $T$ takes a cosine to a sine vanishing at $a$, whereas $T^*$ integrates back from $b$. The cosines diagonalise $T^*T$, not $T$. The [continuous-function spectrum calculation](../volterra-operator-spectrum.md) concerns the same integration rule with the supremum norm, not this Hilbert-space norm.

## Expansion

- The rule $(Tf)(x)=\int_a^x f(t)\,dt$ defines a compact, injective operator; its adjoint is $(T^*g)(x)=\int_x^b g(t)\,dt$.
- The complex spectrum of $T$ is $\{0\}$ and its point spectrum is empty: for nonzero $z$, the equation $Tf=zf$ would give $zf'=f$ with $f(a)=0$ for the continuous representative.
- For $z\in\mathbb C\setminus\{0\}$ the resolvent, in the convention $R(z)=(T-zI)^{-1}$, is $(R(z)f)(x)=-z^{-1}f(x)-z^{-2}\int_a^x e^{(x-t)/z}f(t)\,dt$ almost everywhere.
- The positive operator $A=T^*T$ has integral kernel $K(x,t)=b-\max(x,t)$ and trivial kernel as a linear map.
- For $\lambda>0$, a nonzero class $u$ satisfies $Au=\lambda u$ exactly when it has a $C^2$ representative satisfying $-\lambda u''=u$, $u'(a)=0$ and $u(b)=0$.
- Put $\omega_n=(n+\tfrac12)\pi/L$ for $n\ge0$. The spectrum of $A$ is $\{0\}\cup\{\omega_n^{-2}:n\ge0\}$; each positive eigenvalue is simple. Its normalised eigenfunctions $c_n(x)=\sqrt{2/L}\cos(\omega_n(x-a))$ form an orthonormal basis.
- The functions $s_n(x)=\sqrt{2/L}\sin(\omega_n(x-a))$ form the output orthonormal basis: $Tc_n=\omega_n^{-1}s_n$ and $T^*s_n=\omega_n^{-1}c_n$. Thus the singular values are $\omega_n^{-1}$, not $\omega_n^{-2}$.
- The unitary change of variable $(Uf)(y)=\sqrt L\,f(a+Ly)$ onto $L^2([0,1],dy)$ gives $UTU^{-1}=L T_1$, where $T_1$ integrates from zero on the unit interval. In particular $\|T\|=2L/\pi$, while $\|A\|=4L^2/\pi^2$.

Integration with *two moving limits* is a different example: on $L^2([-1,1])$, $(Sf)(x)=\int_{-x}^x f(t)\,dt$ uses oriented limits. Its outputs are odd and it kills odd inputs, so $S^2=0$. This is not the fixed-left-endpoint operator $T$ on an interval of length two.

### Steps still needed for the interval statement

The unit-interval results below separate the spectrum of the integration operator from the eigenvalue problem for its adjoint product. The following steps still need separate treatment:

- Establish the unitary change of interval and the transport of the operator, resolvent and singular system. Netuka's formula concerns Lebesgue integrals, not the operator identities.
- Relate the nullspaces of $T$ and $T^*T$, and address membership of zero in their spectra separately.
- Prove the converse from the mixed boundary conditions to the integral eigenvalue equation. The [mixed endpoint calculation](mixed-endpoint-conditions.md) starts with an eigenvector.
- Establish the output basis and the singular-vector identities over the complex field. The [explicit pair of bases](real-unit-interval-singular-system.md) in Ramlau, Koutschan and Hofmann is for real functions.

## Depends on

- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Oriented interval integration](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [The $L^p$ space of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert spaces](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Singular-value convention for compact operators on complex Hilbert spaces](../../../eigenvalue-inequalities/singular-values-after-left-or-right-composition.md)
- [The unit-interval operator $T_1$](unit-interval-integration.md)
- [Bounded linear operators and the operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert bases](../../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md), [cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md) and [sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md)
- [Eigenspaces of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [The Hilbert-space adjoint](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Positivity of a Hilbert-space operator](../../../bounded-operators/positive-operator-hilbert.md)

## Proof depends on

- [Unit-interval compactness](triangle-kernel-and-compactness.md)
- [Spectrum on the unit interval](unit-interval-spectrum.md)
- [Resolvent on the unit interval](unit-interval-resolvent.md)
- [Backward integration for the adjoint](backward-integration.md)
- [Integral kernel of the adjoint product](adjoint-product-kernel.md)
- [Nullspaces of adjoint products](../../../spectral-theory/partial-hilbert-operators/spectral-partners-of-a-closed-operator/the-two-adjoint-products-and-their-zero-modes.md)
- [Exclusion of zero as an eigenvalue of the product](zero-eigenspace-of-the-adjoint-product.md)
- [Mixed endpoint conditions for positive eigenvalues](mixed-endpoint-conditions.md)
- [The cosine eigenbasis](cosine-eigenbasis.md)
- [The two operator norms on the unit interval](unit-interval-norms.md)
- [The real unit-interval singular system](real-unit-interval-singular-system.md)
- [Interchanging the two integrations](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [The Fredholm alternative for a compact operator](../../../compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Zero belongs to the spectrum in infinite dimension](../../../compact-and-fredholm/spectrum-of-compact-operators/zero-mem-spectrum-of-is-compact-operator.md)
- [Completeness of the nonzero eigenspaces off the kernel](../../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/orthogonal-i-sup-eigenspaces-ne-zero-eq.md)
- [Change of variables in a Lebesgue integral](../../../../real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–19, §§1.4–1.5 and the worked solution of E.14 in §1.9: (1)–(6), pp. 76–79, for the unit-interval spectrum and resolvent, adjoint, positive product, mixed endpoint conditions and norm; (7)–(9), pp. 79–80, for the distinct operator with symmetric integration limits.
- Ivan Netuka, [*The Change-of-Variables Theorem for the Lebesgue Integral*](https://actamath.savbb.sk/pdf/acta1906.pdf), *Acta Universitatis Matthiae Belii, series Mathematics* 19 (2011), Theorem 1, (1), p. 37, and Comment 2, p. 40, for the change of variables in a Lebesgue integral and its extension beyond compactly supported continuous integrands.
- Ronny Ramlau, Christoph Koutschan and Bernd Hofmann, [*On the singular value decomposition of n-fold integration operators*](https://www.tu-chemnitz.de/mathematik/inverse_probleme/fulltext/RKH.pdf), in *Inverse Problems and Related Topics*, Springer, 2020, pp. 237–256. In the linked author version see §1, (2), Facts 1–2 and (5), pp. 2–3, §3, (7), p. 4, and §4, Proposition 5, p. 8, for both bases, their normalisation and the two singular-vector identities on **real** $L^2([0,1])$.
