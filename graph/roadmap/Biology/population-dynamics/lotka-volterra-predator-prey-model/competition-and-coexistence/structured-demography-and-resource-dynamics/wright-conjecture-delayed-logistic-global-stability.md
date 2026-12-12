# Wright's conjecture (van den Berg–Jaquette global stability theorem)

This node covers E. M. Wright's conjecture (1955) for Hutchinson's delayed logistic equation and its complete proof by J. B. van den Berg and J. Jaquette (2018). After shifting and rescaling $y(t) = N(t)/K - 1$, Hutchinson's delayed logistic equation becomes Wright's equation:

$$
y'(t) = -\alpha\, y(t - 1)\bigl(1 + y(t)\bigr), \qquad \alpha > 0.
$$

Wright proved global asymptotic stability of $y \equiv 0$ for all $\alpha \in (0, 3/2]$ (and linearized stability holds for all $\alpha < \pi/2$, with a supercritical Hopf bifurcation producing slowly oscillating periodic solutions at $\alpha = \pi/2$), conjecturing that $y \equiv 0$ is globally attracting for the entire sharp range $\alpha \in (0, \pi/2]$. Combining B. Bánhelyi et al.'s exclusion of periodic orbits on $[1.5, 1.5706]$ with rigorous computer-assisted Hopf-bifurcation normal-form enclosure near $\alpha = \pi/2$, van den Berg and Jaquette proved that Wright's equation has no nontrivial slowly oscillating periodic solutions for $\alpha \le \pi/2$, establishing global asymptotic stability of $y \equiv 0$ for every $\alpha \in (0, \pi/2]$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reduction of Wright's conjecture (via the global attractor and slowly oscillating periodic solutions of Jones/Walther) to non-existence of slowly oscillating periodic orbits on $(3/2, \pi/2]$.
2. Wright's classical bound establishing global attraction for $\alpha \in (0, 3/2]$ (extending the local contraction bound $\alpha < \sqrt{5} - 1$).
3. Local uniqueness and strict supercriticality of the Hopf bifurcation branch on $(\pi/2 - \varepsilon, \pi/2 + \varepsilon)$ together with global exclusion on $[3/2, \pi/2 - \varepsilon]$ (van den Berg and Jaquette, 2018).

## Sources

- J. B. van den Berg and J. Jaquette, "A proof of Wright's conjecture", *Journal of Differential Equations* 264 (2018), 7412–7462.
- E. M. Wright, "A non-linear difference-differential equation", *Journal für die reine und angewandte Mathematik* 194 (1955), 66–87.
