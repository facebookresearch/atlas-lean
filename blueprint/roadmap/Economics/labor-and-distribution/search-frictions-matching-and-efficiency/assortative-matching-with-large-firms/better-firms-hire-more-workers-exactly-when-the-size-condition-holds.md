
# Better firms hire more workers exactly when the size condition holds

Under the hypotheses of [the assignment equations](differential-positive-sorting-solves-the-assignment-equations.md), the size of the firm of type $y \in \mu(I)$ is $s(y) = \theta(\mu^{-1}(y))$, the workers it hires per unit of resource. For every $x \in I$, $s$ is differentiable at $y = \mu(x)$ with

$$s'(\mu(x)) = \frac{\theta(x)\, \theta'(x)}{H(x)},$$

so $s'(\mu(x)) > 0$ if and only if $H(x)\, F_{23} > F_{14}$ at $(x, \mu(x), \theta(x), 1)$. If $H F_{23} > F_{14}$ along the whole assignment on $I$, better firms hire strictly more workers on $\mu(I)$; if $H F_{23} < F_{14}$ throughout, strictly fewer.

## Depends on

- [Differential positive sorting solves the assignment equations](differential-positive-sorting-solves-the-assignment-equations.md)

## Proof depends on

- [Differential positive sorting solves the assignment equations](differential-positive-sorting-solves-the-assignment-equations.md): $\mu' = H/\theta$ and the formula for $\theta'$.
- Mathlib (pinned), `HasDerivAt.of_local_left_inverse` in `Mathlib/Analysis/Calculus/Deriv/Inverse.lean`: the derivative of an inverse function.
- Mathlib (pinned), `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg` in `Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`: the global monotonicity statements.

Since $\mu$ is continuous and strictly increasing with $\mu'(x) = H(x)/\theta(x) > 0$, its inverse is differentiable at $\mu(x)$ with derivative $\theta(x)/H(x)$. The chain rule gives the formula for $s'$, whose sign is that of $\theta'(x)$. By the assignment equations, $\theta'(x)$ has the sign of $H F_{23} - F_{14}$, because $F_{34} > 0$. The last statements follow from the sign of $s'$ on the interval $\mu(I)$.

## Sources
- J. Eeckhout and P. Kircher, "Assortative matching with large firms", *Econometrica* 86(1):85–132, 2018, <https://doi.org/10.3982/ECTA14450> (version read: the authors' accepted manuscript in the University of Edinburgh repository; its numbering may differ from the journal article): Section 3.2, Proposition 3 for positive assortative matching, and its proof.
