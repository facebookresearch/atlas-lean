# Occupancy probability for a Poisson roadmap tile

Let $d\ge 2$, $n\ge 1$, $k\ge 1$, and $F\ge 1$ be integers. Let $X_{\mathrm{free}}\subseteq\mathbb R^d$ be a Borel set of finite positive Lebesgue measure $V$. A tile in $X_{\mathrm{free}}$ has one open inner cube of side $n^{-1/d}$ and $F$ open outer cubes of side $n^{-1/d}/2$, all pairwise disjoint and contained in $X_{\mathrm{free}}$. Draw a Poisson number of points with mean $n$, independently and uniformly in $X_{\mathrm{free}}$ conditional on that number. Put $\lambda=2^{-d}/V$. The probability that the inner cube contains no point and every outer cube contains at least $k+1$ points is

$$\exp(-1/V)\left(1-\exp(-\lambda)\sum_{j=0}^{k}\frac{\lambda^j}{j!}\right)^F.$$

For fixed $d,k,F,V$ this probability is positive and independent of $n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Karaman and E. Frazzoli, Sampling-based Algorithms for Optimal Motion Planning, The International Journal of Robotics Research (2011), Sec. 4.2.1, proof of Theorem 31 and Fig. 5, manuscript pp. 25–26, https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf.
