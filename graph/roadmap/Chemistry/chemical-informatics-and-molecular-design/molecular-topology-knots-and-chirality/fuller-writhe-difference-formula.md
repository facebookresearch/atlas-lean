# Fuller Writhe Difference Formula

If two closed space curves have tangent indicatrices that are never antipodal at equal parameter values, their writhes differ, modulo $2$, by $1/(2\pi)$ times the signed spherical area swept by the geodesic arcs joining the two indicatrices.

Let $\mathbf{r}_0, \mathbf{r}_1 : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^3$ be smooth embeddings with nowhere vanishing derivatives, defining simple closed curves $C_0$ and $C_1$ with a common parameter $s$. Let $\mathbf{T}_i(s) = \mathbf{r}_i'(s) / |\mathbf{r}_i'(s)|$ be their unit tangent indicatrices, which are closed curves on the unit sphere $S^2$. The writhe of a simple closed curve $C$ parametrized by $\mathbf{r}$ is the Gauss double integral

$$
\mathrm{Wr}(C) = \frac{1}{4\pi} \int_0^1 \!\! \int_0^1 \frac{\big(\mathbf{r}(s) - \mathbf{r}(t)\big) \cdot \big(\mathbf{r}'(s) \times \mathbf{r}'(t)\big)}{|\mathbf{r}(s) - \mathbf{r}(t)|^3}\, ds\, dt .
$$

Assume that $\mathbf{T}_0(s) \ne -\mathbf{T}_1(s)$ for every $s$, so the denominator below is positive, and define

$$
A = \int_0^1 \frac{\big(\mathbf{T}_0(s) \times \mathbf{T}_1(s)\big) \cdot \big(\mathbf{T}_0'(s) + \mathbf{T}_1'(s)\big)}{1 + \mathbf{T}_0(s) \cdot \mathbf{T}_1(s)}\, ds ,
$$

the signed area on $S^2$ swept by the shortest great-circle arc from $\mathbf{T}_0(s)$ to $\mathbf{T}_1(s)$ as $s$ runs once around.

**Theorem.** Under these hypotheses

$$
\mathrm{Wr}(C_1) - \mathrm{Wr}(C_0) \equiv \frac{A}{2\pi} \pmod 2 .
$$

## Context

Fuller's formula replaces the nonlocal double integral for writhe by a single integral relative to a reference curve, which makes writhe computable along elastic-rod models of supercoiled closed DNA and other filaments. It is the standard tool in rod mechanics for tracking writhe under deformation.

## Depends on

None.

## Proof depends on

- [Calugareanu-White-Fuller Ribbon Theorem Lk = Tw + Wr](calugareanu-white-fuller-theorem.md)

## Expansion

Equip each curve $C_i$ with a ribbon whose normal is parallel transported, or use a framing defined from the geodesic homotopy between the indicatrices. The ribbon theorem $\mathrm{Lk} = \mathrm{Tw} + \mathrm{Wr}$ expresses $\mathrm{Wr}(C_i)$ modulo integers in terms of a total twist, and comparing the two twists along the geodesic homotopy $\mathbf{T}_\lambda$ between $\mathbf{T}_0$ and $\mathbf{T}_1$ gives a holonomy defect equal to the swept area divided by $2\pi$ by the Gauss-Bonnet theorem on $S^2$. The ambiguity is an even integer because changes of linking number for parallel-transport framings of the two curves enter with even parity, which yields the congruence modulo $2$. Prerequisites are the ribbon theorem, the Gauss-Bonnet formula for holonomy of parallel transport on the sphere, smooth dependence of the geodesic interpolation on $s$ (guaranteed by the non-antipodal hypothesis), and the parity analysis of framing changes.

## Sources

- [F. B. Fuller, Decomposition of the linking number of a closed ribbon: a problem from molecular biology, Proceedings of the National Academy of Sciences USA 75 (1978) 3557-3561](https://doi.org/10.1073/pnas.75.8.3557)
