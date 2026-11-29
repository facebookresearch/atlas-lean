# Momentum sum rule of the Field–Feynman recursive quark jet

In the Field–Feynman recursive ("chain decay") model of a quark jet, the density $F(z)$ of primary mesons solves $F(z) = f(1-z) + \int_z^1 f(\eta) F(z/\eta)\,d\eta/\eta$. Taking moments solves it exactly, and the first moment gives $\int_0^1 zF(z)\,dz = 1$: the mesons carry all the quark's momentum.

**Model.** Let $f$ be a probability density on $[0, 1]$: $f \ge 0$ and $\int_0^1 f(\eta)\,d\eta = 1$. Here $f(\eta)\,d\eta$ is the probability that the first-rank primary meson leaves the momentum fraction $\eta$ to the remaining cascade, so the meson itself takes $1 - \eta$; each later step repeats the same law on the remaining momentum (the scaling assumption). Extend $f(1 - z) = 0$ and $F(z) = 0$ for $z \notin [0, 1]$. The single-particle density $F$ of primary mesons of all ranks is required to satisfy

$$
F(z) = f(1 - z) + \int_z^1 f(\eta)\, F(z/\eta)\, \frac{d\eta}{\eta}, \qquad 0 < z \le 1 .
$$

**Theorem.** Assume $c = \int_0^1 \eta\, f(\eta)\,d\eta < 1$, which fails only when $f$ is concentrated at $\eta = 1$. Then:

1. the equation has exactly one measurable solution $F \ge 0$ with $\int_0^1 z\,F(z)\,dz < \infty$, given by the convergent series $F = \sum_{k \ge 0} K^k f(1 - \cdot)$, $(K\phi)(z) = \int_z^1 f(\eta)\phi(z/\eta)\,d\eta/\eta$;
2. for every real $r \ge 1$, with $M(r) = \int_0^1 z^{r} F(z)\,dz$, $A(r) = \int_0^1 z^{r} f(1 - z)\,dz$ and $C(r) = \int_0^1 \eta^{r} f(\eta)\,d\eta$,

    $$
    M(r) = A(r) + C(r)\,M(r), \qquad M(r) = \frac{A(r)}{1 - C(r)} ;
    $$

3. in particular, at $r = 1$,

    $$
    \int_0^1 z\, F(z)\, dz = 1 .
    $$

Scope: the identity counts primary mesons only and holds for any $f$ with $c < 1$; it is a property of the model, not a fit. Field and Feynman note that $F$ behaves like a constant times $1/z$ at small $z$, so the number of primary mesons above a fixed momentum grows logarithmically with the quark momentum. The flavor, spin and transverse-momentum parameters of the model and the fitted shape of $f$ are not part of the theorem.

## Depends on

None.

## Proof depends on

None.

## Expansion

Multiply the equation by $z^{r}$ and integrate: the substitution $z = \eta w$ turns the convolution term into $C(r)M(r)$, which is the source's moment form, Eqs. (2.6)–(2.7). At $r = 1$, $A(1) = \int_0^1 (1 - \eta) f(\eta)\,d\eta = 1 - c$ and $C(1) = c$. Existence, uniqueness and convergence of the series in the weighted space $\{\phi : \int_0^1 z|\phi(z)|\,dz < \infty\}$ follow because $K$ has norm $c < 1$ there, which also justifies the exchange of integrals for $r \ge 1$. The source inverts the kernel in moment space, its Eqs. (2.8)–(2.9); an acceptance check is that the series in item 1 agrees with that inversion.

## Sources

- R. D. Field and R. P. Feynman, "A parametrization of the properties of quark jets", Nuclear Physics B 136 (1978), 1–76, Sec. 2: definition of $f$ and its normalization, Eqs. (2.1)–(2.3); integral equation Eq. (2.5); moment form Eqs. (2.6)–(2.7). Equation numbers as in the preprint CALT-68-618 (1977). https://doi.org/10.1016/0550-3213(78)90015-9
- R. P. Feynman, R. D. Field and G. C. Fox, "Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets", Physical Review D 18 (1978), 3320–3343, Eqs. (3.9)–(3.10), p. 3326 (the parametrization of $f$ used there). https://doi.org/10.1103/PhysRevD.18.3320
