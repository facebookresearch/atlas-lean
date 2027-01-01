# Two-index nearest-neighbor sample compression

**Definition (Hanneke–Kontorovich–Sabato–Weiss, §3, p. 2134; distinct-center case).** Let $(\mathcal X,\rho)$ be a metric space with a fixed measurable total order, and let $S=((x_i,y_i))_{i=1}^n$ be a nonempty sample with $x_i\in\mathcal X$ and $y_i\in\{0,1\}$. Take an even integer $m=2d$ with $1\le d\le n$ and a number $\alpha\in[0,1]$. A labeled list $C$ with distinct feature points is an $(\alpha,m)$-compression of $S$ if there are two index tuples $(i_1,\ldots,i_d)$ and $(j_1,\ldots,j_d)$, with entries in $\{1,\ldots,n\}$, such that

$$
C=((x_{i_a},y_{j_a}))_{a=1}^d,\qquad \frac{1}{n}\sum_{b=1}^n\mathbf{1}\{h_C(x_b)\ne y_b\}\le\alpha.
$$

Here $h_C$ assigns to a query point the label of its closest center in $C$, taking the least center in the fixed total order when distances tie. Requiring the centers $x_{i_1},\ldots,x_{i_d}$ to be pairwise distinct rules out conflicting labels at a single center; this is the case used by OptiNet. The two tuples let a center and its assigned label come from different observations, so at most $m$ sample observations determine the classifier.

## Depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)

## Sources

- S. Hanneke, A. Kontorovich, S. Sabato and R. Weiss, *Universal Bayes consistency in metric spaces*, Annals of Statistics 49(4) (2021), §2, pp. 2132–2133 (empirical error, tie-breaking, and paired indices), and §3, pp. 2133–2134 (net centers, Algorithm 1, and the definition of $(\alpha,m)$-compression). <https://doi.org/10.1214/20-AOS2029>
