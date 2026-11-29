# Momentum sum rule of the Field–Feynman recursive quark jet

In the Field–Feynman recursive ("chain decay") model of a quark jet, the density $F(z)$ of primary mesons solves $F(z) = f(1-z) + \int_z^1 f(\eta) F(z/\eta)\,d\eta/\eta$. Taking moments solves it, and the first moment gives $\int_0^1 zF(z)\,dz = 1$: the primary mesons carry all the quark's momentum.

**Model (Field and Feynman, Eqs. (2.1)–(2.5)).** Let $f$ be a probability density on $[0, 1]$: $f \ge 0$ and $\int_0^1 f(\eta)\,d\eta = 1$. Here $f(\eta)\,d\eta$ is the probability that the first-rank primary meson leaves the momentum fraction $\eta$ to the remaining cascade, so the meson itself takes $1 - \eta$; the remaining cascade is distributed like a jet of the remaining momentum (the scaling assumption). Extend $f(1 - z) = 0$ and $F(z) = 0$ for $z \notin [0, 1]$. The density $F$ of primary mesons of all ranks satisfies

$$
F(z) = f(1 - z) + \int_z^1 f(\eta)\, F(z/\eta)\, \frac{d\eta}{\eta}, \qquad 0 < z \le 1 .
$$

**Conditional model target.** Assume $c = \int_0^1 \eta\, f(\eta)\,d\eta < 1$, which fails only when $f$ is concentrated at $\eta = 1$. Then:

1. the deferred analytic target is existence and uniqueness up to almost-everywhere equality of a measurable solution $F \ge 0$ in weighted $L^1((0,1),z\,dz)$, with equality in the equation interpreted almost everywhere. The proposed representation is the series $F = \sum_{k \ge 0} K^k f(1 - \cdot)$, $(K\phi)(z) = \int_z^1 f(\eta)\phi(z/\eta)\,d\eta/\eta$;
2. for every real $r \ge 1$, with $M(r) = \int_0^1 z^{r} F(z)\,dz$, $A(r) = \int_0^1 z^{r} f(1 - z)\,dz$ and $C(r) = \int_0^1 \eta^{r} f(\eta)\,d\eta$,

    $$
    M(r) = A(r) + C(r)\,M(r), \qquad M(r) = \frac{A(r)}{1 - C(r)} ;
    $$

3. in particular, at $r = 1$,

    $$
    \int_0^1 z\, F(z)\, dz = 1 .
    $$

**What the source states and what is added.** In the preprint numbering: $f$ and its normalization are Eqs. (2.1)–(2.2), p. 6, and the chain-decay and scaling assumptions are stated on pp. 5–6 ("the remaining hadrons are distributed in exactly the same way as the hadrons which come from a jet originated by a quark of type b with momentum $W_1$", and "for very high momenta, all distributions scale"); $F$ and the integral equation are Eqs. (2.4)–(2.5), p. 7; the moments $M(r) = \int_0^1 z^r F(z)\,dz$ and $C(r) = \int_0^1 \eta^r f(\eta)\,d\eta$ are Eqs. (2.6a,b), p. 7, and $M(r) = A(r) + C(r)M(r)$, $M(r) = A(r)/(1 - C(r))$ with $A(r) = \int_0^1 z^r f(1-z)\,dz$ are Eqs. (2.7a–c), p. 8. The source inverts the kernel formally in moment space, Eqs. (2.8)–(2.9), p. 8, and states no existence, uniqueness or convergence result and no condition such as $c < 1$: item 1 and the hypotheses of item 2 are added. Item 3 is not written in the source: it is the value of Eq. (2.7b) at $r = 1$. The source's flavor-resolved momentum fractions, Eq. (2.35), p. 17, $\int z\,P_q^{a\bar b}(z)\,dz = \delta_{qa}\gamma_b \bar z + \gamma_a\gamma_b(1 - \bar z)$ with $\bar z = \int z f(1-z)\,dz$, Eq. (2.36a), add up to one when the flavor probabilities $\gamma$ do, but the source does not write that sum either. The fitted shape of $f$ and the flavor, spin and transverse-momentum parameters are not part of the theorem.

## Depends on

None.

## Proof depends on

None.

## Expansion

**Source hold.** The paper supplies the moment recurrence, not an existence or uniqueness theorem in weighted $L^1$. Establish the contraction and convergence there before promoting item 1; items 2–3 use a nonnegative solution with finite first moment. The normalized first moment is a conditional specialization of the recursion, not a quoted equation in the paper.

Multiply the equation by $z^{r}$ and integrate; the substitution $z = \eta w$ turns the convolution term into $C(r)M(r)$. At $r = 1$, $A(1) = 1 - c$ and $C(1) = c$. In the weighted space $\{\phi : \int_0^1 z|\phi(z)|\,dz < \infty\}$ the operator $K$ has norm $c < 1$, which gives item 1 and justifies the exchange of integrals for $r \ge 1$. An acceptance check is that the series in item 1 agrees with the source's inversion (2.9).

## Sources

- R. D. Field and R. P. Feynman, "A parametrization of the properties of quark jets", Nuclear Physics B 136 (1978), 1–76. The verified passages are from the 1977 preprint CALT-68-618, not from the journal edition. The [INSPIRE record](https://inspirehep.net/literature/5957) identifies CALT-68-618 as the preprint of this refereed article. Matching its recurrence and flavor-resolved moment equations to the journal text remains a source check. https://doi.org/10.1016/0550-3213(78)90015-9
