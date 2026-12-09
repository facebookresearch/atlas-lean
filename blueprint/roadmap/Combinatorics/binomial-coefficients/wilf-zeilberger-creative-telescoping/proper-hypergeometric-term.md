# Proper hypergeometric term

A bivariate function $F(n, k)$ over a field $K$ of characteristic $0$ is a proper hypergeometric term when it factors as a polynomial times a finite ratio of factorials of integer-linear forms in $(n, k)$ and an exponential factor $\xi^k$.

Let $K$ be a field of characteristic $0$. A bivariate function $F(n, k)$ (taking values in $K$ on its domain in $\mathbb{N} \times \mathbb{Z}$) is a **proper hypergeometric term** if it can be written in the form

$$
F(n, k) = P(n, k)\, \frac{\prod_{s=1}^{u} (a_s n + b_s k + c_s)!}{\prod_{s=1}^{v} (u_s n + v_s k + w_s)!}\, \xi^k
$$

where $P \in K[n, k]$ is a polynomial, $\xi \in K^\times$, the slopes $a_s, b_s, u_s, v_s$ are integers, and the offsets $c_s, w_s$ are constants (with $c_s, w_s \in \mathbb{Z}$ in the integer-argument combinatorial setting, or $c_s, w_s \in K$ using rising factorials / Gamma ratios with $1/(-m-1)! = 0$ for $m \in \mathbb{N}$).

The term $F(n, k)$ is **well-defined** at $(n, k)$ whenever no numerator factorial argument $a_s n + b_s k + c_s$ is a negative integer, and is set to $0$ whenever at least one denominator factorial argument $u_s n + v_s k + w_s$ is a negative integer while all numerator factorial arguments are nonnegative integers. Every proper hypergeometric term is hypergeometric in both $n$ and $k$ (its shift ratios $F(n+1, k)/F(n, k)$ and $F(n, k+1)/F(n, k)$ are rational functions in $K(n, k)$), whereas a general bivariate hypergeometric term with an irreducible quadratic denominator factor such as $1/(n^2 + k^2 + 1)$ need not be proper.

## Depends on

- [Hypergeometric term over a field](../gosper-petkovsek-summation/hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](../gosper-petkovsek-summation/similar-hypergeometric-terms.md)

## Proof depends on

- [Hypergeometric term over a field](../gosper-petkovsek-summation/hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](../gosper-petkovsek-summation/similar-hypergeometric-terms.md)

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (§2–§3), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 4 (§4.4, Definition 4.4.1), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5 (§5.5), <https://doi.org/10.1007/978-3-7091-0445-3>.
