# Feynman scaling implies a logarithmically rising multiplicity

If inclusive particle densities in a high-energy hadron collision depend only on transverse momentum $Q$ and the scaled longitudinal momentum $x = P_z/W$, distributed as $f(Q, x)\,dP_z\,d^2Q/E$ with an energy-independent $f$, then the mean number of particles grows like $2\ln W$ times $\int f(Q, 0)\,d^2Q$.

**Model (Feynman's scaling hypothesis).** In the center-of-mass frame each incoming hadron has longitudinal momentum $W$. A particle of a fixed kind with mass $\mu > 0$, transverse momentum $Q \in \mathbb{R}^2$ and longitudinal momentum $P_z$ has energy $E = (\mu^2 + Q^2 + P_z^2)^{1/2}$. The hypothesis is that the mean number of such particles in $dP_z\, d^2Q$ is

$$
f(Q, P_z/W)\, \frac{dP_z\, d^2Q}{E}, \qquad |P_z| \le W,
$$

with $f : \mathbb{R}^2 \times [-1, 1] \to [0, \infty)$ independent of $W$.

**Theorem.** Assume $f$ is measurable, $x \mapsto f(Q, x)$ is continuous at $x = 0$ for almost every $Q$, and $\int_{\mathbb{R}^2} \sup_{|x| \le 1} f(Q, x)\,(1 + |\ln(\mu^2 + Q^2)|)\, d^2Q < \infty$. Then the mean multiplicity

$$
\langle n \rangle(W) = \int_{\mathbb{R}^2} \int_{-W}^{W} f(Q, P_z/W)\, \frac{dP_z}{E}\, d^2Q
$$

is finite for every $W > 0$ and

$$
\lim_{W \to \infty} \frac{\langle n \rangle(W)}{\ln W} = 2 \int_{\mathbb{R}^2} f(Q, 0)\, d^2Q .
$$

The hypothesis is a phenomenological proposal, and Feynman presents it as an induction rather than a deduction; the theorem is the exact consequence of the stated model, not a statement about measured cross sections.

## Depends on

None.

## Proof depends on

None.

## Expansion

Substitute $P_z = xW$: with $m_T = (\mu^2 + Q^2)^{1/2}$, $dP_z/E = dx/(x^2 + m_T^2/W^2)^{1/2}$, and $\int_{-1}^{1} (x^2 + \varepsilon^2)^{-1/2}\,dx = 2\,\mathrm{arsinh}(1/\varepsilon)$, which is $2\ln W - 2\ln m_T + 2\ln 2 + o(1)$ with $\varepsilon = m_T/W$. Split the $x$ integral at $|x| = \eta$: the part $|x| > \eta$ is bounded uniformly in $W$, and on $|x| \le \eta$ continuity at $0$ gives $f(Q, 0) + o_\eta(1)$; dominated convergence in $Q$ uses the integrability hypothesis, the logarithm in it covering the $\ln m_T$ term. In Feynman's words, as $W \to \infty$ at fixed $x$, $dP_z/E$ becomes $dx/x$, and the $x \to 0$ region produces the logarithm. Feynman's partons, the constituents whose longitudinal-momentum distributions this paper proposes, belong to the same paper but are not needed for this page.

## Sources

- R. P. Feynman, "Very High-Energy Collisions of Hadrons", Physical Review Letters 23 (1969), 1415–1417, pp. 1415–1416 (the variables $x = P_z/W$ and $Q$, the $dP_z/E$ distribution, and the logarithmic rise of multiplicity). https://doi.org/10.1103/PhysRevLett.23.1415
