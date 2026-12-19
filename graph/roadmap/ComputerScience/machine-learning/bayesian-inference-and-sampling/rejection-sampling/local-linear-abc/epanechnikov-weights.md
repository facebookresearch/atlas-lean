# Epanechnikov weights for simulated summaries

Let $s\in\mathbb R^q$ be the observed summary, let $s_i\in\mathbb R^q$ be a simulated summary, and write $t_i=\lVert s_i-s\rVert_2$ for their Euclidean distance after scaling the summary coordinates. At tolerance $\delta>0$, with positive normalizing constant $c$, the **Epanechnikov weight** assigned to this simulation is

$$
 w_i=K_\delta(t_i)=
 \begin{cases}
 \dfrac{c}{\delta}\bigl(1-(t_i/\delta)^2\bigr), & 0\le t_i\le\delta,\\
 0, & t_i>\delta.
 \end{cases}
$$

## Depends on

Euclidean distance between the observed and simulated summaries.

## Proof depends on

None; this defines the weight.

## Mathlib references

- [Euclidean summary space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L113 "EuclideanSpace")

## Sources

- M. A. Beaumont, W. Zhang and D. J. Balding, [*Approximate Bayesian computation in population genetics*](https://doi.org/10.1093/genetics/162.4.2025), *Genetics* **162** (2002), pp. 2026–2027, “Regression adjustment and weighting” and equation (5).
