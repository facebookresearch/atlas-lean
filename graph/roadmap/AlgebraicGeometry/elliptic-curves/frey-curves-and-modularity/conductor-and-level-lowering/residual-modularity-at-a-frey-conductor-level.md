# A trace-congruence realization at a Frey conductor level

Let $a,b,c$ be nonzero integers and $p\ge 5$ a prime. Suppose they form a Frey package:

$$
a^p+b^p=c^p,\qquad \gcd(a,b)=1,\qquad a\equiv 3\pmod 4,\qquad 2\mid b.
$$

Write $E$ for the rational Frey equation

$$
y^2+xy=x^3+\frac{b^p-1-a^p}{4}x^2-\frac{a^p b^p}{16}x
$$

and $\mathcal O$ for the ring of algebraic integers in $\mathbb C$.

There is a positive squarefree integer $N$ such that every prime dividing $N$ divides $abc$ and the following witnesses exist at this same level:

- an integral Weierstrass equation $W$ obtained from $E$ by a change of variables over $\mathbb Q$;
- a complex cusp form $f$ of weight two on $\Gamma_0(N)$ with the normalization below;
- a maximal ideal $\mathfrak m$ of $\mathcal O$ containing $p$.

Write $u_n$ for the coefficient of index $n\ge 0$ in the width-one Fourier expansion of $f$ at infinity. For every prime $\ell\ne p$ dividing neither $N$ nor the discriminant $\Delta(W)$, one has

$$
u_\ell\in\mathcal O,\qquad u_\ell\equiv \ell+1-\#W(\mathbb F_\ell)\pmod{\mathfrak m},
$$

where the count on the reduction includes the point at infinity. The same ideal works for all these primes.

The normalization requires $u_1=1$, $u_{mn}=u_m u_n$ for coprime nonnegative integers $m,n$, and, for every prime $q$ and integer $r\ge 0$,

$$
u_{q^{r+2}}=u_q u_{q^{r+1}}-\begin{cases}
q u_{q^r} & q\nmid N,\\
0 & q\mid N.
\end{cases}
$$

The level condition does not require every prime dividing $abc$ to divide $N$. The conclusion concerns trace congruences, not an isomorphism of representations.

## Depends on

- [Frey packages](../frey-curves/frey-package.md)
- [Rational Frey equation](../frey-curves/frey-curve.md)
- [Integral models over the rationals](../../reduction-and-integral-models/semistable-model/is-integral-model-of.md)
- [Trace matching and levels](../trace-modularity-and-lifting/trace-matching-modularity-and-levels.md)
- [Frobenius trace](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Width-one Fourier coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)

## Proof depends on

- [Integral Frey equation](../frey-curves/frey-curve-int.md)
- [Semistability of the integral Frey equation](../frey-curves/frey-is-semistable-model.md)
- [Modularity at exact conductor level](../../reduction-and-integral-models/modular-model-conductor/is-modular-model-of-exact-conductor-leve.md)
- [Irreducibility at three or five](../torsion-and-irreducibility/irreducibility-at-three-or-five-for-semistable-models.md)
- [Residual modularity at three with level and inertia constraints](../trace-modularity-and-lifting/residual-modularity-at-three-from-an-integral-eigensystem.md)
- [Exact-level lifting at three with an inertia condition](../trace-modularity-and-lifting/modularity-lifting-at-three-with-an-inertia-condition.md)
- [Semistable 3–5 switch](../trace-modularity-and-lifting/semistable-three-five-switch-by-trace-congruence.md)
- [Residual modularity at five by trace congruence](../trace-modularity-and-lifting/residual-modularity-at-five-by-trace-congruence.md)
- [Exact-level lifting at three or five when the residual prime squared does not divide the level](../trace-modularity-and-lifting/modularity-lifting-at-three-or-five-with-nonsquare-residual-level.md)
- [Lying over for integral extensions](../../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/lying-over.md)
- [Maximality in integral extensions](../../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/maximality-in-integral-extensions.md)

## Expansion

The missing result is exact-conductor modularity for the integral Frey equation $W_0$. It requires a positive squarefree level $M$ with $q\mid M$ if and only if $q\mid\Delta(W_0)$ for every prime $q$, and a normalized weight-two cusp form on $\Gamma_0(M)$ whose Fourier coefficient at each prime $\ell\nmid M$ equals $\ell+1-\#W_0(\mathbb F_\ell)$ in $\mathbb C$.

## Conventions

For the input carrier and the integral-to-rational comparison, see [Frey packages and their models](../trace-modularity-and-lifting/normalized-fermat-solutions-and-frey-curves.md).

## Sources

- Anthropic, [FreyPackage.modularRepOfConductorLevel](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_modularRepOfConductorLevel.lean#L131).
- Anthropic, [the proof route](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md).
