# Khoo loop-gain criterion for periodic breathing

For the linearized chemical control of breathing with loop gain $\kappa$, steady breathing is stable while the loop gain at the $180$-degree frequency is below one; just above that threshold the unstable roots are a conjugate pair near $\pm i\omega_c$, giving oscillations with period near $2\pi/\omega_c$.

Let small deviations about steady breathing obey a linear time-invariant loop with characteristic equation $1+\kappa G_1(s)=0$, $\kappa>0$, where $G_1$ has real coefficients, is analytic and bounded on $\operatorname{Re}s\ge0$, satisfies $G_1(s)\to0$ uniformly as $|s|\to\infty$ there and $G_1(0)>0$. Assume there is exactly one $\omega_c>0$ with $G_1(i\omega_c)\in(-\infty,0]$, that in fact $G_1(i\omega_c)<0$, that $\operatorname{Im}G_1(i\omega)$ changes sign at $\omega_c$, and that $G_1'(i\omega_c)\ne0$. Put $\mathrm{LG}(\kappa)=\kappa|G_1(i\omega_c)|$ and $\kappa_c=1/|G_1(i\omega_c)|$.

**Theorem (Khoo, Kronauer, Strohl and Slutsky, 1982).** Under the hypotheses above, all closed-loop roots lie in $\operatorname{Re}s<0$ if $\mathrm{LG}(\kappa)<1$, while if

$$
\mathrm{LG}(\kappa)>1
$$

exactly two roots, counted with multiplicity, lie in $\operatorname{Re}s>0$. At $\kappa=\kappa_c$ the roots $\pm i\omega_c$ are simple and are the only roots with $\operatorname{Re}s\ge0$, and for $\kappa>\kappa_c$ close to $\kappa_c$ the two unstable roots are a nonreal conjugate pair close to $\pm i\omega_c$, so growing perturbations oscillate with period close to $2\pi/\omega_c$.

## Depends on

None.

## Proof depends on

- [Nyquist's stability theorem](../../../../Analysis/control-theory/feedback-stability-and-classical-design/nyquist-s-stability-theorem.md)
- [Rouché's theorem for a simple closed curve](../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linearized chemical control of breathing as a feedback loop with gain kappa times a fixed stable transfer function, characteristic equation 1 + kappa G_1(s) = 0
2. Nyquist count with multiplicity when the frequency response meets the closed negative real axis only once, at a strictly negative value with a transversal crossing
3. Simple imaginary roots at the critical gain and their continuation as the unstable nonreal pair just above it

## Sources

- [M. C. K. Khoo, R. E. Kronauer, K. P. Strohl and A. S. Slutsky, *Factors inducing periodic breathing in humans: a general model*, J. Appl. Physiol. 53 (1982), 644-659](https://doi.org/10.1152/jappl.1982.53.3.644)
