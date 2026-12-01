# Stability of the adapted state requires breaking detailed balance

In the [Langevin model of adaptive negative feedback](langevin-model-of-adaptive-negative-feedback.md), with positive constants $\omega_a, \omega_m, \Delta_a, \Delta_m$, consider the noise-free dynamics $\dot a = F_a(a, m, s)$, $\dot m = F_m(a, m)$ at a fixed stimulus $s$. Assume that $m^*$ satisfies $G(s, m^*) = a_0$ and that $G(s, \cdot)$ is continuously differentiable near $m^*$ with $g = \partial_m G(s, m^*) > 0$, so that $(a_0, m^*)$ is a steady state. Write $C = \Delta_m \omega_a / (\Delta_a \omega_m)$ and

$$\beta_c = \frac{C g}{C g + 1} \in (0, 1).$$

**Theorem.** Let $(\tau, \Delta)$ be the trace and determinant of the Jacobian of the noise-free vector field at $(a_0, m^*)$. If $\beta > \beta_c$, the pair $(\tau, \Delta)$ is [linearly stable](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-linearly-stable.md). If $\beta < \beta_c$, it is [linearly unstable](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-linearly-unstable.md). In particular, the equilibrium model $\beta = 0$ has a linearly unstable adapted state.

**Attribution.** The source states the condition: "linear stability analysis shows that this steady state is only stable when" $\beta > \beta_c$, with $\beta_c$ as above (its equation (4)). The Jacobian, the linear-stability conclusion for $\beta > \beta_c$ and the linear-instability conclusion for $\beta < \beta_c$ (a saddle, since $\Delta < 0$) are derived on this page in the Expansion; the source does not display them. The source's further argument through an effective potential $H(m)$, obtained by averaging over the fast variable $a$, is in its Supplementary Information, which was not read, and is not used here. The case $\beta = \beta_c$ is not covered.

## Depends on

- [Langevin model of adaptive negative feedback](langevin-model-of-adaptive-negative-feedback.md)
- [Linear stability of a trace–determinant pair](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-linearly-stable.md)
- [Linear instability of a trace–determinant pair](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-linearly-unstable.md)

## Proof depends on

- [Langevin model of adaptive negative feedback](langevin-model-of-adaptive-negative-feedback.md)
- [Linear stability of a trace–determinant pair](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-linearly-stable.md)
- [Linear instability of a trace–determinant pair](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-linearly-unstable.md)
- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

At $(a_0, m^*)$ the factor $a - a_0$ vanishes, so $\partial_m F_m = 0$. The Jacobian has entries $\partial_a F_a = -\omega_a$, $\partial_m F_a = \omega_a g$, $\partial_a F_m = -\omega_m [\beta - (1 - \beta) C g]$ and $\partial_m F_m = 0$. Its trace is $\tau = -\omega_a < 0$ and its determinant is $\Delta = \omega_a \omega_m g\, [\beta - (1 - \beta) C g]$, which is positive exactly when $\beta (1 + C g) > C g$, that is when $\beta > \beta_c$, and negative when $\beta < \beta_c$. The roots of $z^2 - \tau z + \Delta$ have negative real parts when $\tau < 0 < \Delta$, and a positive real root when $\Delta < 0$.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Read in the authors' accepted manuscript in PubMed Central (PMC3378065, NIHMS359045), not the publisher's version of record: equations (2)–(3) and equation (4) with the sentence stating the stability condition ("linear stability analysis shows that this steady state is only stable when" β > β_c). The Jacobian and both stability directions are derived on this page; the Supplementary Information (effective potential H(m)) was not read.
