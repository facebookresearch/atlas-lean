# Generalized Pareto distribution function

For a real shape $\xi$ and a scale $\beta>0$, the generalized Pareto CDF $H_{\xi,\beta}:\mathbb R\to[0,1]$ is the following function of the excess $y$:

$$
H_{\xi,\beta}(y)=\begin{cases}
0,&y<0,\\
1-\exp(-y/\beta),&y\ge0,\ \xi=0,\\
1-(1+\xi y/\beta)^{-1/\xi},&y\ge0,\ \xi\ne0,\ 1+\xi y/\beta>0,\\
1,&\xi<0,\ y\ge-\beta/\xi.
\end{cases}
$$

## Interpret the branches

At zero the CDF is zero for every shape. With negative shape the last branch includes the finite upper endpoint; do not evaluate a real power on a negative base. With positive shape there is no finite upper endpoint. Shape zero gives an exponential **excess** CDF, not a Gumbel **maximum** CDF. The formula defines a model, not the empirical distribution of observations above a threshold.

## Depends on

- [Distribution functions](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Proof depends on

None.

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.12](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=21)
- [Richard A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), slide 15 (conditional excess model)](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=7)
