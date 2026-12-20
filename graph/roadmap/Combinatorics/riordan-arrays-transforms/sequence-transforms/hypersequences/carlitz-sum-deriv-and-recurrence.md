# Derivative and recurrence of the shifted alternating binomial power sums

For natural numbers $\ell,m$ and complex numbers $x,y$, write

$$p_{\ell,m}(x,y) = \sum_{k=0}^m (-1)^k \binom{m}{k} (kx+y)^\ell,$$

with $0^0=1$, and put $c_{\ell,m}(n) = p_{\ell,m}(1,n+1)$ for $n \in \mathbb{C}$.
For $\ell,m \ge 1$ and every complex $n$, the complex derivative is
$c'_{\ell,m}(n) = \ell\,c_{\ell-1,m}(n)$ and the values satisfy

$$c_{\ell,m}(n) = (m+n+1)\,c_{\ell-1,m}(n) - m\,c_{\ell-1,m-1}(n).$$

## Sources

- [Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*, INTEGERS 24 (2024), Article A70 (Corollary 4, Equation (3.38))](<https://math.colgate.edu/~integers/y70/y70.pdf>) (not read; unverified).
