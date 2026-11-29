# Feynman scaling implies a logarithmically rising multiplicity

If inclusive particle densities in a high-energy hadron collision depend only on transverse momentum $Q$ and the scaled longitudinal momentum $x = P_z/W$, distributed as $f(Q, x)\,dP_z\,d^2Q/E$ with an energy-independent $f$, then the mean number of particles grows like $2\ln W$ times $\int f(Q, 0)\,d^2Q$.

**Model (an idealization of Feynman's scaling proposal).** In the center-of-mass frame each incoming hadron has longitudinal momentum $W$. A particle of a fixed kind with mass $\mu > 0$, transverse momentum $Q \in \mathbb{R}^2$ and longitudinal momentum $P_z$ has energy $E = (\mu^2 + Q^2 + P_z^2)^{1/2}$. The model takes the mean number of such particles in $dP_z\, d^2Q$ to be

$$
f(Q, P_z/W)\, \frac{dP_z\, d^2Q}{E}, \qquad |P_z| \le W,
$$

with $f : \mathbb{R}^2 \times [-1, 1] \to [0, \infty)$ independent of $W$.

**Proposed exact limit (deferred).** Assume $f$ is measurable, $x \mapsto f(Q, x)$ is continuous at $x = 0$ for almost every $Q$, and $\int_{\mathbb{R}^2} \sup_{|x| \le 1} f(Q, x)\,(1 + |\ln(\mu^2 + Q^2)|)\, d^2Q < \infty$. Then the mean multiplicity

$$
\langle n \rangle(W) = \int_{\mathbb{R}^2} \int_{-W}^{W} f(Q, P_z/W)\, \frac{dP_z}{E}\, d^2Q
$$

is finite for every $W > 0$ and

$$
\lim_{W \to \infty} \frac{\langle n \rangle(W)}{\ln W} = 2 \int_{\mathbb{R}^2} f(Q, 0)\, d^2Q .
$$

**What the source states and what is added.** Feynman's letter (p. 1416) states the form $f_i(Q, P_z/W)\,dP_z\,d^2Q/(\mu_i^2 + Q^2 + P_z^2)^{1/2}$ "for not too large $x$", with $f_i(Q, x)$ "ultimately independent of $W$" and having a limit $f_i(Q)$ for small $x$, and concludes that, because $dP_z/E$ becomes $dx/x$, the mean multiplicity "rises logarithmically with $W$". The variables $x = P_z/W$ and $Q$, with transverse momenta limited independently of $W$, are introduced on p. 1415. The letter calls its proposals the result of an induction rather than a deduction. Exact $W$-independence on all of $|x| \le 1$, the support $|P_z| \le W$, the regularity and integrability hypotheses, and the coefficient $2\int f(Q, 0)\,d^2Q$ are not in the source: the theorem is a modern corollary that the letter motivates. The letter does not use the word "parton"; Feynman's parton picture appears in his conference report cited there (footnote 2) and is not needed here.

## Depends on

None.

## Proof depends on

None.

## Expansion

**Source hold.** The qualitative small-$x$ prediction is documented. The global envelope and exact normalized limit are a separate mathematical target. Before marking that target ready, supply an independent reference or a checked domination argument covering both the $x$ and transverse-momentum integrals under the stated hypotheses.

Substitute $P_z = xW$: with $m_T = (\mu^2 + Q^2)^{1/2}$, $dP_z/E = dx/(x^2 + m_T^2/W^2)^{1/2}$, whose integral over $[-1, 1]$ is $2\,\mathrm{arsinh}(W/m_T)$. Split the $x$ integral at $|x| = \eta$ and use continuity at $0$ on $|x| \le \eta$ and dominated convergence in $Q$.

## Sources

- R. P. Feynman, "Very High-Energy Collisions of Hadrons", Physical Review Letters 23 (1969), 1415–1417: variables, p. 1415; the $dP_z/E$ distribution and the logarithmic rise, p. 1416, second column. https://doi.org/10.1103/PhysRevLett.23.1415
