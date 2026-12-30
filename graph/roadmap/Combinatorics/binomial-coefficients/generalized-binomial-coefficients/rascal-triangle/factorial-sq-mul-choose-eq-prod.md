# Binomial coefficients from products of Rascal numbers

For natural numbers $n$ and $m$
with $m \le n$ (with truncated natural subtraction $n - 1 = 0$ when $n = m = 0$),

$$(m!)^2 \binom{n-1}{m} = \prod_{k=1}^{m} (R_{n,k} - 1),$$

where $R_{n,k} = k(n-k) + 1$ is the Rascal number for $0 \le k \le n$.

Equivalently, $\frac{1}{(m!)^2} \prod_{k=1}^{m} (R_{n,k} - 1) = \binom{n-1}{m}$.

## Sources

- Amelia Gibbs and Brian K. Miceli, *Two Combinatorial Interpretations of Rascal Numbers*, J. Integer Seq. 27 (2024), Article 24.8.2, Corollary 15, <https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.html>. The source states it for $1 \le m \le n$; the case $m = 0$ is derived here.
