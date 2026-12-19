# Sethi's optimal quarantine programmes

Quarantining infectives at a bounded rate to minimize combined infection and quarantine costs over an epidemic leads to a bang-bang optimal policy whose switching boundary in the susceptible-infective plane can be found by Green's theorem.

Let $\dot S=-\beta SI$, $\dot I=\beta SI-\gamma I-uI$ with $\beta,\gamma>0$, $S(0),I(0)>0$, and measurable quarantine rate $u(t)\in[0,u_{\max}]$, and let the cost over the whole epidemic be $J=\int_0^\infty\bigl(a\beta SI+b\,uI\bigr)dt$ with $a,b>0$. Since the problem is autonomous and linear in $u$, the integral can be rewritten as a line integral along the trajectory in the $(S,I)$ plane.

**Theorem (Sethi, 1978).** Under the hypotheses above, the optimal quarantine policy is bang-bang, with no singular arc, and is given by a switching boundary $\Sigma$ in the $(S,I)$ plane, obtained from the sign of the Green's-theorem integrand, such that

$$
u^*(S,I)=\begin{cases}u_{\max},&(S,I)\text{ on the quarantine side of }\Sigma,\\0,&\text{otherwise}.\end{cases}
$$

Comparing any two admissible trajectories with common endpoints, the difference in cost equals a double integral over the enclosed region whose integrand has one sign on each side of $\Sigma$, which forces the bang-bang synthesis.

## Depends on

None.

## Proof depends on

- [Final susceptible fraction as a function of the first integral](../../behavior-and-control/optimal-control-of-epidemics/final-susceptible-of-first-integral.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Controlled epidemic with quarantine and reduction to an autonomous phase-plane problem.
2. Green's-theorem comparison of trajectories and the switching boundary.
3. Bang-bang synthesis of the optimal policy and exclusion of singular arcs.

## Sources

- [S. P. Sethi, *Optimal Quarantine Programmes for Controlling an Epidemic Spread*, Journal of the Operational Research Society 29 (1978), 265-268](https://doi.org/10.1057/jors.1978.55)
