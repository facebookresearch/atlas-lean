# Tomlinson-Bodmer theorem on failure of programmed cell death and differentiation as causes of tumours

In compartment models of stem, semi-differentiated and differentiated cells, tissue size is stable only if loss by death and differentiation outweighs renewal; a small reduction of apoptosis can remove the equilibrium, while feedback can instead shift it to a larger benign size.

Let $S, D \ge 0$ be stem and differentiated cell numbers obeying $S' = (\alpha - \beta - \gamma)S$, $D' = \beta S - \delta D$ with renewal rate $\alpha > 0$, differentiation rate $\beta > 0$, stem death (apoptosis) rate $\gamma \ge 0$ and differentiated-cell death rate $\delta > 0$; in the feedback version $\beta$ or $\gamma$ is a smooth increasing function of $S$ as in the source.

**Theorem (Tomlinson–Bodmer 1995).** Under the hypotheses above the linear model has nonzero steady states only on the critical set $\alpha = \beta + \gamma$, where $D^* = \beta S^*/\delta$, and if $\alpha > \beta + \gamma$ the populations grow exponentially; with increasing feedback $\beta(S)$ and $\beta_\infty = \lim_{S \to \infty}\beta(S) < \infty$, a positive equilibrium exists, and is then globally asymptotically stable for $S(0) > 0$, if and only if

$$
\beta(0) + \gamma < \alpha < \beta_\infty + \gamma ,
$$

so reducing apoptosis $\gamma$ to at most $\alpha - \beta_\infty$ causes unbounded growth (malignant), whereas within the window the equilibrium merely moves to a larger size (benign growth).

## Depends on

None.

## Proof depends on

- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Compartment ODE model of renewal, differentiation and apoptosis
2. Equilibria and their stability in the linear and feedback models
3. Threshold for unbounded growth and the benign shift of the equilibrium

## Sources

- [I. P. M. Tomlinson and W. F. Bodmer, *Failure of programmed cell death and differentiation as causes of tumors: some simple mathematical models*, Proc. Natl. Acad. Sci. USA 92 (1995), 11130-11134](https://doi.org/10.1073/pnas.92.24.11130)
