# Fixed-point representation of a functional variational inequality

Let $f$ be a proper lower semicontinuous convex function on $\mathbb{R}^n$ and $F$ a map from $\operatorname{dom} f$ into $\mathbb{R}^n$. A point $\bar v$ solves the variational inequality of functional type $\mathrm{VI}(f, F)$ if $\bar v \in \operatorname{dom} f$ and $-F(\bar v) \in \partial f(\bar v)$. For $c > 0$, $\operatorname{prox}_{cf}$ is the [proximal map](../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md) of $cf$, the resolvent $(I + c\,\partial f)^{-1}$.

**Theorem.** For every $c > 0$, a point $\bar v \in \operatorname{dom} f$ solves $\mathrm{VI}(f, F)$ if and only if

$$\bar v = \operatorname{prox}_{cf}\big(\bar v - c F(\bar v)\big).$$

**Proof.** By the characterization of the proximal map with $\lambda = c$, at the point $u = \bar v - cF(\bar v)$ the equation holds exactly when $(u - \bar v)/c \in \partial f(\bar v)$. Since $(u - \bar v)/c = -F(\bar v)$, this is the condition $-F(\bar v) \in \partial f(\bar v)$. ∎

## Depends on

- [The proximal map of a lower semicontinuous convex function](../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)

## Proof depends on

None.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 3, Proposition 1, (3.8), with its proof, and (3.9). Locators are to the published article, read from the copy on the second author's university page, page 38.
