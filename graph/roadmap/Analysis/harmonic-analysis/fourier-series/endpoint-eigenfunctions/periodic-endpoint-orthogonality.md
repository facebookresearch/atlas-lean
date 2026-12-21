# Orthogonality for distinct periodic endpoint eigenvalues

Let $a<b$. Let $u$ and $v$ be real eigenfunctions of $-y''$ on $[a,b]$, both with periodic endpoint conditions on their values and first derivatives. If their eigenvalues $\lambda$ and $\mu$ are distinct, then

$$\int_a^b u(t)v(t)\,dt=0.$$

Indeed, subtracting the two differential equations after cross-multiplication gives

$$(\lambda-\mu)\int_a^b u(t)v(t)\,dt=\bigl[u(t)v'(t)-u'(t)v(t)\bigr]_{t=a}^{t=b}.$$

The endpoint expressions are equal by the two periodic conditions.

## Depends on

- [Eigenfunctions with Neumann or periodic endpoint conditions](endpoint-eigenfunctions.md): here both eigenfunctions satisfy the periodic, not the Neumann, conditions on the same interval.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the integral uses ordinary length measure, with unit weight.

## Proof depends on

- [Product rule for the diffusion term](../../../ordinary-differential-equations/mechanical-and-engineering-models/continuum-balances/deriv-mul-deriv.md): the rule for a function times a first derivative applies to each term of $uv'-u'v$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the derivative to obtain the endpoint difference.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §4.1.2, (4.3), p. 190, and §4.1.3, Theorem 4.1.1, p. 193. The theorem states periodic orthogonality and the proof gives the integrated identity. Checking the last boundary equality for the periodic case is posed as an exercise in Exercise 4.1.1, p. 193.
