# Barycentric weights for Chebyshev points

Let $n \ge 1$ be an integer. For each of the two families of Chebyshev points $x_0,\dots,x_n$ on $[-1,1]$, let $w_j$ denote the [barycentric weights](barycentric-weights.md) used in the [second barycentric formula](second-barycentric-formula.md), before cancelling any common factor:

$$w_j = \prod_{\substack{0 \le k \le n \\ k \ne j}} (x_j - x_k)^{-1}.$$

For each family there is a positive constant $c$, independent of the index, such that for all $0 \le i,j \le n$:

- **First kind.** For $x_j = \cos\theta_j$ with $\theta_j = (2j+1)\pi/(2n+2)$,

    $$w_j = c(-1)^j \sin\theta_j, \qquad |w_i| \le (n+1)|w_j|.$$

- **Second kind.** For $x_j = \cos(j\pi/n)$, put $\delta_j = 1/2$ if $j = 0$ or $j = n$, and $\delta_j = 1$ otherwise. Then

    $$w_j = c(-1)^j \delta_j, \qquad |w_i| \le 2|w_j|.$$

In either family, for real $a < b$, mapping each node $x_j$ to $a + (b-a)(x_j+1)/2$ on $[a,b]$ multiplies every weight by $2^n/(b-a)^n$.

## Sources

- J.-P. Berrut and L. N. Trefethen, "Barycentric Lagrange interpolation", *SIAM Review* 46(3):501–517, 2004, Section 5, the identity (5.2), the formulas (5.3) (first kind) and (5.4) (second kind), and the remark on the interval $[a, b]$ (not read; unverified). <https://people.maths.ox.ac.uk/trefethen/barycentric.pdf>
