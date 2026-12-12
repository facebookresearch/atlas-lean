# Du-Lou theorem on spreading, vanishing and transition for nonlinear diffusion problems with free boundaries

For general reaction terms with free boundaries at both ends, solutions spread, vanish or (for bistable and combustion types) converge to a transition state, and along monotone families of initial data the switch is a sharp threshold.

Let $f \in C^1$ with $f(0) = 0$ be of monostable, bistable or combustion type as in the source (with $f(1) = 0$ and $f'(1) < 0$), and let $\mu > 0$. Consider $u_t = u_{xx} + f(u)$ for $g(t) < x < h(t)$, $u = 0$ at $x = g(t), h(t)$, $g'(t) = -\mu u_x(t, g(t))$, $h'(t) = -\mu u_x(t, h(t))$, with $-g(0) = h(0) = h_0 > 0$ and admissible initial data. Let $\phi_\sigma$, $\sigma > 0$, be a family of initial data increasing in $\sigma$ with $\phi_\sigma \to 0$ as $\sigma \to 0$ and $\phi_\sigma \to \infty$ uniformly on an interval as $\sigma \to \infty$.

**Theorem (Du–Lou 2015).** Under the hypotheses above every solution satisfies exactly one of: spreading, $(g, h) \to \mathbb{R}$ and $u \to 1$ locally uniformly; vanishing, $h - g$ stays bounded and $u \to 0$ uniformly; or transition (bistable and combustion cases only), $(g, h) \to \mathbb{R}$ and $u$ converges locally uniformly to the ground state $V(\cdot - x_0)$ (bistable) or to the ignition level $\theta$ (combustion). There is $\sigma^* \in [0, \infty)$ with

$$
\sigma < \sigma^* \Rightarrow \text{vanishing}, \qquad \sigma > \sigma^* \Rightarrow \text{spreading} ,
$$

and at $\sigma = \sigma^*$ transition occurs in the bistable and combustion cases, vanishing in the monostable case.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)
- [Hopf's boundary-point lemma](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-sided Stefan problem, comparison principles and monotone dependence on data
2. Zero-number arguments and classification of omega-limit sets
3. Sharp threshold along monotone families of initial data

## Sources

- [Y. Du and B. Lou, *Spreading and vanishing in nonlinear diffusion problems with free boundaries*, J. Eur. Math. Soc. 17 (2015), 2673-2724](https://doi.org/10.4171/JEMS/568)
