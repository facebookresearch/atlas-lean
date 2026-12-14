# Spatial support of an observation

A soil core represents the material collected, not just the coordinate written on its label. A point reading and a core average can therefore be different random variables even if their reported locations coincide.

Let $Z(s)$ be a real field on sites $s$ in a domain $D$. A finite observation support consists of sites $s_1,\ldots,s_m$ and fixed fractions $a_j\geq 0$ with $\sum_j a_j=1$. For a quantity that averages linearly, the supported value is

$$
X_a=\sum_{j=1}^m a_j Z(s_j).
$$

One site with fraction one gives a point. Equal-volume pieces of a composite receive equal fractions; unequal volumes receive their volume fractions if the target is a volume average. These fractions **define what was measured**. They are not the prediction weights to be chosen later.

## From a sampling map to a table

Record the location, footprint, units and measured value for each observation; specify the target's footprint too. In planar coordinates with common length units, the lag from $s_i$ to $s_j$ is the vector $s_j-s_i$. Norms alone discard direction. Two measurements made at nearly the same location need not be independent replicates, and pooling different core lengths changes the variable being compared.

For a continuous block $B$ of finite positive volume, its uniform average is $|B|^{-1}\int_B Z(s)\,ds$ when this integral exists. The finite formula is exact on discrete support. Using it for a continuous block is quadrature; the grid and fractions are part of that approximation.

## Check your interpretation

Two pieces of volumes $1$ and $3$ have concentrations $2$ and $6$ per unit volume. Their volume-average concentration is $(2+3\cdot6)/4=5$, not the unweighted mean $4$. Neither answer is a new point measurement at the composite's centroid.

## Depends on

None.

## Proof depends on

None.

## Sources

- [*Choosing the Discretization Level for Block Property Estimation*](https://geostatisticslessons.com/lessons/discretization), “Discretization” and “Composite Size”: each node represents a volume; the displayed block average uses equal volumes.
- D. G. Rossiter, [*An introduction to applied geostatistics*, Lecture 5](https://www.css.cornell.edu/faculty/dgr2/_static/files/distance_ed_geostats/ov5.pdf), “Topic: Block Kriging” and “Integration of semivariances for block kriging,” for a continuous block versus its discretization.
