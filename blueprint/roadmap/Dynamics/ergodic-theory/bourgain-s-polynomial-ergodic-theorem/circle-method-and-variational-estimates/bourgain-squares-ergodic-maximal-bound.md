# Bourgain's $\ell^p$ maximal inequality along squares

The discrete maximal operator along perfect squares $\sup_{N \ge 1} |N^{-1} \sum_{n=0}^{N-1} f(m + n^2)|$ is bounded on $\ell^p(\mathbb{Z})$ for every $1 < p \le \infty$.

For a function $f : \mathbb{Z} \to \mathbb{C}$ and integer $N \ge 1$, write the discrete ergodic average along squares as

$$(A_N^{(2)} f)(m) = \frac{1}{N} \sum_{n=0}^{N-1} f(m + n^2), \qquad m \in \mathbb{Z}.$$

Then for every $p \in (1, \infty]$ there exists a constant $C_p > 0$ depending only on $p$ such that for all $f \in \ell^p(\mathbb{Z})$,

$$\left\| \sup_{N \ge 1} |A_N^{(2)} f| \right\|_{\ell^p(\mathbb{Z})} \le C_p \|f\|_{\ell^p(\mathbb{Z})}.$$

The $p = \infty$ case is trivial with $C_\infty = 1$, and the $p = 2$ case (Bourgain 1988) reduces via the circle method to major-arc quadratic Gauss sums $|S(a/q)| \lesssim q^{-1/2}$, minor-arc Weyl decay, and Bourgain's multi-frequency maximal bound. Extending the bound to $1 < p < 2$ (Bourgain 1989) uses restricted weak-type interpolation combined with major-arc $\ell^1$ kernel estimates. At $p = 1$, strong $\ell^1$ boundedness fails trivially (testing $f = \delta_0$ gives maximal value $1/(k+1)$ at $-k^2$), and even weak-type $(1, 1)$ and $L^1$ almost-everywhere convergence fail (Buczolich–Mauldin 2010).

## Depends on

- [Polynomial ergodic averages](../polynomial-ergodic-average.md)

## Proof depends on

- [Weyl differencing and minor-arc decay for polynomial multipliers](weyl-differencing-minor-arc-bound.md)
- [Hardy–Littlewood major-arc approximation for polynomial multipliers](hardy-littlewood-major-arc-approximation.md)
- [Bourgain's multi-frequency maximal inequality](bourgain-multi-frequency-maximal-inequality.md)
- [Polynomial ergodic averages](../polynomial-ergodic-average.md)

## Remarks

By Calderón transference, this yields the $L^p$ maximal bound accompanying [Bourgain's polynomial ergodic theorem](../bourgain-polynomial-ergodic.md) in the quadratic case $P(n) = n^2$.

## Sources

- J. Bourgain, *On the maximal ergodic theorem for certain subsets of the integers*, Israel J. Math. 61(1) (1988), 39–72, [DOI: 10.1007/bf02776301](https://doi.org/10.1007/bf02776301).
- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, Theorem 1, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
- Z. Buczolich and R. D. Mauldin, *Divergent square averages*, Ann. of Math. 171(3) (2010), 1479–1530, [DOI: 10.4007/annals.2010.171.1479](https://doi.org/10.4007/annals.2010.171.1479).
