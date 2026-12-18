# Conway–Perelson bistability model of HIV post-treatment control

An HIV model with a latent reservoir and an effector-cell response whose stimulation and exhaustion saturate can be bistable: for an intermediate range of immune-response strengths a high-viremia set point and a low-viremia control state are both stable, separated by the stable manifold of a saddle.

Let target cells $T$, productively infected cells $I$, latently infected cells $L$, virus $V$ and effector cells $E$ follow the Conway-Perelson system with positive parameters, in which effectors are stimulated at a rate $b_E\frac{I}{K_B+I}E$ and exhausted at a rate $d_E\frac{I}{K_D+I}E$ with $K_B,K_D>0$, and kill infected cells at rate $mEI$, $m>0$. Equilibria are positive solutions of the steady-state equations.

**Theorem (Conway and Perelson, 2015).** Under the hypotheses above, there are parameter values, with effector stimulation in an intermediate range, at which the system has two locally asymptotically stable positive equilibria, a high-viral-load set point and a low-viral-load control state, separated by a saddle equilibrium whose stable manifold divides the positive state space; as the stimulation strength varies these branches terminate in saddle-node bifurcations, where

$$
\det J(x^*)=0 \text{ at the equilibrium } x^* ,
$$

Whether a trajectory after treatment interruption converges to the control state depends on its full initial state relative to this separatrix; along the specific interruption scenarios studied in the source, smaller latent reservoirs lead to control.

## Depends on

None.

## Proof depends on

- [Saddle-node bifurcation normal form](../../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/saddle-node-bifurcation-normal-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Model with latent reservoir and saturating effector stimulation and exhaustion; equilibrium equations.
2. Reduction of the equilibria to a scalar equation and the saddle-node bifurcations bounding the bistable region.
3. Separatrix and reservoir-size threshold for post-treatment control.

## Sources

- [J. M. Conway and A. S. Perelson, *Post-treatment control of HIV infection*, Proceedings of the National Academy of Sciences USA 112 (2015), 5467-5472](https://doi.org/10.1073/pnas.1419162112)
