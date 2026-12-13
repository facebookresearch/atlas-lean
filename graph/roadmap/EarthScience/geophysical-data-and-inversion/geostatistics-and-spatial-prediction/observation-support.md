# Spatial support of an observation

Let $Z(s)$ be a real random field on sites $s$ in a domain $D$: each $Z(s)$ is a real function of the outcome. A finite observation support consists of sites $s_1,\ldots,s_m \in D$ and fixed fractions $a_j\geq 0$ with $\sum_j a_j=1$; sites and fractions do not depend on the outcome. For a quantity that averages linearly, the supported value is the centre of mass of the field values at the sites with weights $a_j$, and at every outcome it equals

$$
X_a=\sum_{j=1}^m a_j Z(s_j).
$$

In particular:

- one site $s \in D$ with fraction one is an observation support, and its supported value is the point value $Z(s)$;
- $m \ge 1$ equal-volume pieces at sites of $D$ with fractions $1/m$ form an observation support, with supported value $\frac1m\sum_j Z(s_j)$;
- pieces at sites of $D$ with volumes $v_j \ge 0$ and $\sum_j v_j > 0$, with their volume fractions $v_j / \sum_k v_k$, form an observation support, with supported value $\sum_j v_j Z(s_j) / \sum_j v_j$, the volume average.

These fractions define what was measured; they are not the prediction weights to be chosen later.

## Sources

- [*Choosing the Discretization Level for Block Property Estimation*](https://geostatisticslessons.com/lessons/discretization), “Discretization” and “Composite Size”: each node represents a volume; the displayed block average uses equal volumes.
- D. G. Rossiter, [*An introduction to applied geostatistics*, Lecture 5](https://www.css.cornell.edu/faculty/dgr2/_static/files/distance_ed_geostats/ov5.pdf), “Topic: Block Kriging” and “Integration of semivariances for block kriging,” for a continuous block versus its discretization.

The first source's "Discretization" section averages an evenly spaced $n \times n$ grid with weight $1/n^2$ at every node; the statement above allows any finite nonnegative fractions summing to one.
