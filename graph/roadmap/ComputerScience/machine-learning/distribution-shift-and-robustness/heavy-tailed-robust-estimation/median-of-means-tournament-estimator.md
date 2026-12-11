# Lugosi–Mendelson median-of-means tournament estimator

The Lugosi–Mendelson tournament estimator aggregates $k$ multivariate block means by selecting a point $a \in \mathbb{R}^d$ that minimizes the radius of the set $T_a$ of competitors closer than $a$ to at least half of the block means.

Let $d \ge 1$, $n \ge 1$, and $1 \le k \le n$ be integers, set $m = \lfloor n / k \rfloor \ge 1$, and let $Z_1, \dots, Z_k \in \mathbb{R}^d$ be the empirical means on $k$ disjoint blocks of size $m$ from $X_1, \dots, X_n$. For each candidate vector $a \in \mathbb{R}^d$, define the set of points that tie or defeat $a$ in a pairwise majority vote over the $k$ block means (Lugosi–Mendelson survey Equation (3.3)):

$$
T_a = \left\{x \in \mathbb{R}^d : \exists J \subseteq \{1, \dots, k\} \text{ with } |J| \ge \frac{k}{2} \text{ such that } \|Z_j - x\|_2 \le \|Z_j - a\|_2 \text{ for all } j \in J\right\},
$$

and define its radius around $a$ by $\operatorname{radius}(T_a) = \sup_{x \in T_a} \|x - a\|_2$.

The page assumes that $n - km$ observations are left out when $k$ does not divide $n$; Lugosi and Mendelson partition all $n$ indices into $k$ blocks of size at least $\lfloor n/k \rfloor$.

The **Lugosi–Mendelson median-of-means tournament estimator** is any minimizer

$$
\hat{\mu}_{\mathrm{LM}} \in \arg\min_{a \in \mathbb{R}^d} \operatorname{radius}(T_a).
$$

In dimension $d = 1$, $\hat{\mu}_{\mathrm{LM}}$ reduces to a sample median of the block means $Z_1, \dots, Z_k$.

## Depends on

- [Univariate median-of-means estimator](univariate-median-of-means-estimator.md)

## Proof depends on

- [Univariate median-of-means estimator](univariate-median-of-means-estimator.md)

## Sources

- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Section 3.4, Equation (3.3). <https://doi.org/10.1007/s10208-019-09427-x>
- G. Lugosi and S. Mendelson, *Sub-Gaussian estimators of the mean of a random vector*, The Annals of Statistics 47(2) (2019), 783–794, Section 2. <https://doi.org/10.1214/17-AOS1639>
