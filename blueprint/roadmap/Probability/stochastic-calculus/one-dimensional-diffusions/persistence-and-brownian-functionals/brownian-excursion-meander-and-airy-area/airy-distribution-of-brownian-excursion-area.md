# Airy distribution of the Brownian excursion area

The Airy distribution is the probability law on $(0, \infty)$ of the integral $\mathcal{A} = \int_0^1 e(t)\,dt$ of a standard normalized Brownian excursion, equivalently the recentered area of a standard Brownian bridge above its minimum.

Let $e = (e(t))_{t \in [0, 1]}$ be a standard normalized Brownian excursion (under the standard Brownian variance convention $\operatorname{Var}(B_t) = t$). The **Brownian excursion area** is the strictly positive random variable

$$
\mathcal{A} = \int_0^1 e(t)\,dt,
$$

and its probability distribution on $(0, \infty)$ is called the **Airy distribution** (named after its Laplace transform and density, which are governed by the zeros of the Airy function $\operatorname{Ai}$).

## Remarks

By Vervaat's transformation, $\mathcal{A}$ has the same distribution as $\int_0^1 b(t)\,dt - \min_{0 \le t \le 1} b(t)$ for a standard Brownian bridge $b$ on $[0, 1]$. Under the alternative diffusivity convention $\operatorname{Var}(B_t) = 2t$, the corresponding excursion area is $\sqrt{2}\,\mathcal{A}$. The Airy law arises as the scaling limit of internal path lengths in random trees, parking functions, and the maximal relative height of $1{+}1$-dimensional Edwards–Wilkinson interfaces.

## Depends on

- [Standard normalized Brownian excursion](normalized-brownian-excursion.md)
- [Vervaat's transformation from Brownian bridge to Brownian excursion](vervaat-transformation-bridge-to-excursion.md)

## Proof depends on

- [Standard normalized Brownian excursion](normalized-brownian-excursion.md)
- [Vervaat's transformation from Brownian bridge to Brownian excursion](vervaat-transformation-bridge-to-excursion.md)

## Sources

- L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23(3) (1991), 557–585, [Cambridge Core](https://doi.org/10.2307/1427622).
- S. Janson, *Brownian excursion area, Wright's constants in graph enumeration, and other Brownian areas*, Probab. Surv. 4 (2007), 80–145, Sections 2–5, [Project Euclid](https://doi.org/10.1214/07-PS104).
- S. N. Majumdar and A. Comtet, *Airy distribution function: from the area under a Brownian excursion to the maximal height of fluctuating interfaces*, J. Stat. Phys. 119 (2005), 777–826, [Springer](https://doi.org/10.1007/s10955-005-3022-4).
