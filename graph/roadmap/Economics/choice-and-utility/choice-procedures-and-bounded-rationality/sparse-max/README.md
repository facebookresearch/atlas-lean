# Sparse max

The sparse max is a boundedly rational version of maximization: before choosing, the agent picks how much attention to pay to each parameter of the problem, trading off a quadratic proxy for the utility loss from ignoring parameters against a penalty $\kappa \sum_i m_i^\alpha$, and then optimizes as if each parameter were scaled by its attention. With a positive penalty weight $\kappa > 0$ and uncorrelated parameters, attention to a parameter is an explicit function of its variance and of how much it matters for the action.

## Idea

With a linear penalty ($\alpha = 1$) attention is exactly zero for unimportant parameters and grows continuously beyond a threshold, so the agent ignores most small factors while responding partially to large ones. Classical maximization is the case $\kappa = 0$.

## Statements

- [Sparse max operator](sparse-max-operator.md)
- [Sparse max with uncorrelated parameters](sparse-max-with-uncorrelated-parameters.md)

## Sources

- X. Gabaix, "A sparsity-based model of bounded rationality", *Quarterly Journal of Economics* 129(4) (2014), 1661–1710, <https://doi.org/10.1093/qje/qju024>.
