# Allowed beta spectrum shape

The statistical model of an allowed beta transition gives the electron energy density $pW(W_0 - W)^2$, with $W$ the electron's total energy and $W_0$ its maximum, in units of the electron rest energy. The definition fixes the density; the statements record its support, endpoint behavior and Kurie linearity.

**Definition.** Work in units with $m_e c^2 = 1$ for energies and $m_e c = 1$ for momenta. Let $W_0 > 1$. For $W \ge 1$ let $p(W) = \sqrt{W^2 - 1}$, and define

$$
\rho_{W_0}(W) = p(W)\, W\, (W_0 - W)^2 \quad \text{for } 1 \le W \le W_0, \qquad \rho_{W_0}(W) = 0 \ \text{otherwise}.
$$

With kinetic energy $T = W - 1$ and endpoint $Q = W_0 - 1$, this is the allowed spectrum $N(T) \propto pE(Q - T)^2$ with a constant shape factor and the Coulomb correction factor set to $1$. Its properties:

1. $\rho_{W_0}$ is continuous, nonnegative, and positive exactly on $(1, W_0)$; hence $Z = \int_{\mathbb R} \rho_{W_0} \in (0, \infty)$ and $\rho_{W_0}/Z$ is a probability density.
2. $\rho_{W_0}(W)/(W_0 - W)^2 \to p(W_0)\, W_0$ as $W \to W_0^-$: the density meets the axis quadratically, with zero slope.
3. $\rho_{W_0}(W)/\sqrt{W - 1} \to \sqrt 2\,(W_0 - 1)^2$ as $W \to 1^+$: the density leaves the axis with infinite slope at zero kinetic energy.
4. On $(1, W_0)$ the Kurie function $K(W) = \sqrt{\rho_{W_0}(W)/(p(W)\,W)}$ equals $W_0 - W$: it is affine and vanishes exactly at the endpoint.

The density is a mathematical model only: the Coulomb factor, forbidden shapes and every measured value lie outside it.

## Depends on

None.

## Proof depends on

None.

## Expansion

Continuity holds because $p(1) = 0$ and $(W_0 - W)^2$ vanishes at $W_0$; positivity on the open interval and compact support give $0 < Z < \infty$. Part 2 is the limit of $p(W)\,W$ at $W_0$. For part 3, $p(W) = \sqrt{(W - 1)(W + 1)}$, so $\rho_{W_0}(W)/\sqrt{W - 1} = \sqrt{W + 1}\; W\,(W_0 - W)^2 \to \sqrt 2\,(W_0 - 1)^2$. Part 4 is the identity $\rho_{W_0}/(pW) = (W_0 - W)^2$ on $(1, W_0)$, where $pW > 0$.

## Sources

Support (read for this page):

- "Beta decay", *Wikipedia*, revision 1387075637, section "Beta emission spectrum" ([permanent link](https://en.wikipedia.org/w/index.php?title=Beta_decay&oldid=1387075637)): $N(T) = C_L(T)F(Z,T)\,pE(Q - T)^2$ with $C_L$ constant for allowed decays; section "Kurie plot" for the linearizing transform.

Attribution (originals were not consulted; cited for attribution only):

- E. Fermi, "Versuch einer Theorie der β-Strahlen. I", *Zeitschrift für Physik* 88 (1934), 161–177, [doi:10.1007/BF01351864](https://doi.org/10.1007/BF01351864)
- E. Fermi, "Tentativo di una teoria dei raggi β", *Il Nuovo Cimento* 11 (1934), 1–19, [doi:10.1007/BF02959820](https://doi.org/10.1007/BF02959820)
- F. N. D. Kurie, J. R. Richardson and H. C. Paxton, "The radiations emitted from artificially produced radioactive substances. I. The upper limits and shapes of the β-ray spectra from several elements", *Physical Review* 49 (1936), 368–381, [doi:10.1103/PhysRev.49.368](https://doi.org/10.1103/PhysRev.49.368)

Scope: the page is the support's formula with $F = 1$ in units of the electron rest energy; dependence on a neutrino mass is a follow-up in the teaching guide, not part of this page.
