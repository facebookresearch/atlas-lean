# Gray–Scott Isolas and Multistability in the Autocatalytic CSTR

For cubic autocatalysis with decay of the autocatalyst in an isothermal stirred-tank reactor, there are at most three steady states, and the response to residence time can show hysteresis, a mushroom, or an isola, with explicit critical ratios.

An isothermal continuous stirred-tank reactor with residence time $t_{\mathrm{res}}>0$ is fed with reactant $A$ at concentration $a_0>0$ and autocatalyst $B$ at concentration $b_0 \ge 0$, and hosts the reactions $A + 2B \to 3B$ with rate $k_1ab^2$ and $B \to C$ with rate $k_2 b$, where $k_1>0$ and $k_2 \ge 0$. In the dimensionless variables $\alpha = a/a_0$, $\beta = b/a_0$, with $\beta_0 = b_0/a_0$, $\tau = k_1 a_0^2 t_{\mathrm{res}}$ and $\kappa = k_2/(k_1a_0^2)$, the steady states are the solutions with $\alpha \in (0,1]$ and $\beta \ge 0$ of

$$
1 - \alpha = \tau\,\alpha\,\beta^2, \qquad \beta - \beta_0 = \tau\,\alpha\,\beta^2 - \kappa\tau\beta .
$$

(i) Cubic reduction. Every steady state satisfies $\beta = (1 - \alpha + \beta_0)/(1+\kappa\tau)$, and $\alpha$ is a root of the cubic

$$
(1-\alpha)(1+\kappa\tau)^2 = \tau\,\alpha\,(1 - \alpha + \beta_0)^2 ;
$$

conversely each root $\alpha \in (0,1]$ gives a steady state. Hence for every $(\beta_0,\kappa,\tau)$ there are at most three steady states.

(ii) No decay. If $\kappa = 0$ and $\beta_0>0$, there is a unique steady state for every $\tau>0$ if $\beta_0 \ge 1/8$, while for $0<\beta_0<1/8$ there is an interval of $\tau$ with exactly three steady states, bounded by two saddle-node points (a single hysteresis loop).

(iii) Isola. If $\beta_0 = 0$ and $\kappa>0$, the state $\alpha = 1$, $\beta = 0$ exists for all $\tau$, and nontrivial steady states ($\beta>0$) exist if and only if $\kappa \le 1/16$ and $\tau_- \le \tau \le \tau_+$, where

$$
\tau_\pm = \frac{\tfrac14 - 2\kappa \pm \sqrt{\tfrac1{16} - \kappa}}{2\kappa^2} ;
$$

there are exactly two for $\tau_- < \tau < \tau_+$ and one at $\tau = \tau_\pm$, so for $0<\kappa<1/16$ the nontrivial branch is a closed curve over $[\tau_-,\tau_+]$ detached from the trivial branch (an isola), which shrinks to the point $\tau = 16$ as $\kappa \to 1/16$.

(iv) Unfolding. For small $\beta_0>0$ and suitable $\kappa>0$, the response diagram in $\tau$ has two disjoint hysteresis intervals (a mushroom); along such a family, as $\kappa$ increases the diagram passes from a single hysteresis loop to a mushroom, then to an isola, and finally to a unique steady state for every $\tau$, the transitions occurring on the hysteresis and isola varieties of the cubic, where it has a degenerate fold in $\tau$.

## Context

This analysis showed that the simplest isothermal autocatalytic chemistry, without thermal feedback, already produces multiple steady states, hysteresis and isolated branches in an open reactor. It is the well-mixed counterpart of the Gray–Scott reaction-diffusion model of chemical patterns.

## Depends on

None.

## Proof depends on

None.

## Expansion

Substituting the first steady-state equation into the second gives $\beta - \beta_0 = (1-\alpha) - \kappa\tau\beta$, that is $\beta(1+\kappa\tau) = 1 - \alpha + \beta_0$, and substituting this back yields the cubic, so (i) follows from the fundamental theorem of algebra. For (ii), the response curve is $\tau(\alpha) = (1-\alpha)/(\alpha(1+\beta_0-\alpha)^2)$ and multiplicity is equivalent to non-monotonicity of $\tau$ on $(0,1)$, which reduces to a discriminant condition equivalent to $\beta_0<1/8$. For (iii), with $\beta_0 = 0$ the nontrivial states satisfy $\alpha\beta = 1/\tau + \kappa$ and $\beta = (1-\alpha)/(1+\kappa\tau)$, hence $\alpha(1-\alpha) = (1+\kappa\tau)^2/\tau$, solvable iff $(1+\kappa\tau)^2 \le \tau/4$, a quadratic inequality in $\tau$ with discriminant $\tfrac1{16} - \kappa$. Part (iv) requires a singularity-theory classification of the cubic in two parameters, locating the hysteresis and isola varieties where the residual, its $\alpha$-derivative and its $\tau$- or second $\alpha$-derivative vanish together. Prerequisites are elementary polynomial algebra, a discriminant computation for cubics, and the implicit-function description of fold points of a one-parameter family of roots.

## Sources

- [P. Gray and S. K. Scott, Autocatalytic reactions in the isothermal, continuous stirred tank reactor: isolas and other forms of multistability, Chem. Eng. Sci. 38 (1983) 29–43](https://doi.org/10.1016/0009-2509%2883%2980132-8)
