
# Complementary slackness verifies a planning solution

In the [planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md), let $\mu(z^t) \ge 0$ be multipliers for each aggregate history, and let $G = (G_t)_{t \ge 0}$ satisfy the recursive firm problem (56),

$$G_t(L, x, z^t) = \sup \Bigl\{ x z_t F(L) - b L - f - C(V, L, x z_t) - \mu(z^t) \bigl[ L + \lambda(m) V \bigr] + \beta (1 - \delta)\, \mathbb E_t\, G_{t+1}\bigl( (1 - s) L + m V,\ x^+,\ z^{t+1} \bigr) \Bigr\},$$

where $\mathbb E_t$ averages over $x^+$ with probabilities $\pi(x^+ \mid x)$ and over $z_{t+1}$ with probabilities $\psi(z_{t+1} \mid z_t)$, and the supremum is over $\delta \in [\delta_0, 1]$, $s \in [s_0, 1]$, $V \ge 0$ and $m \in [0, 1)$ with $(1 - s) L + m V \le \bar L$. The page assumes an employment bound $\bar L > 0$ at least as large as the initial employment of every firm, bounded multipliers $\sup_{z^t} \mu(z^t) < \infty$, bounded $G$, and complementary slackness $\mu(z^t)(1 - u(z^t)) = 0$ for the resource constraint (13) (where $u(z^t) = \sum_{a, x^a} N(x^a, z^t)[L(x^a, z^t) + \lambda(m(x^a, z^t))V(x^a, z^t)]$).

If an allocation $A$ solves every firm problem (56) with multipliers $\mu$, and if the entry condition (57) — $\sum_{x \in X} \pi_0(x)\, G_t(0, x, z^t) \le K(z_t)$ for every $z^t$, with equality whenever $N_0(z^t) > 0$ — and the resource constraint (13) hold for all $z^t$, then $A$ is a solution of the planning problem (12).

## Depends on

- [Planning problem with firm dynamics and search frictions](planning-problem-with-firm-dynamics-and-search-frictions.md)

## Proof depends on

None: the converse follows from the Lagrangian weak-duality argument in the proof of Lemma A.4(b) in Appendix A of the source.

## Sources
- L. Kaas and P. Kircher, "Efficient firm dynamics in a frictional labor market", *American Economic Review* 105(10):3030–3060, 2015, <https://doi.org/10.1257/aer.20131702> (version read: the authors' peer-reviewed accepted manuscript in the University of Edinburgh repository, <https://www.pure.ed.ac.uk/ws/files/19360210/Efficient_Firm_Dynamics.pdf>): Appendix A, the recursive equations (56), Lemma A.4(b) with condition (57), and the converse part of its proof.
