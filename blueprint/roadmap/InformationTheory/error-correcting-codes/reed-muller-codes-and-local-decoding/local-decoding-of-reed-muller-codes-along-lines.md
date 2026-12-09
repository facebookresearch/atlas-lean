# Local decoding of Reed-Muller codes from punctured lines

Let $\mathbb{F}_q$ be a finite field, $d < q - 1$, and $\mathrm{RM}_q(m, d)$ the Reed-Muller code of evaluation tables on $\mathbb{F}_q^m$ of polynomials of total degree at most $d$. Consider the line decoder that, given a received word $w$ and a point $x \in \mathbb{F}_q^m$, picks $v \in \mathbb{F}_q^m$ uniformly at random, reads $w$ only on the $q - 1$ points $x + \lambda v$ with $\lambda \in \mathbb{F}_q \setminus \{0\}$, and outputs $h(0)$ for the unique univariate polynomial $h$ of degree at most $q - 2$ with $h(\lambda) = w(x + \lambda v)$ for all $\lambda \ne 0$. If $w$ differs from a codeword $f \in \mathrm{RM}_q(m, d)$ on at most a $\delta$ fraction of the points of $\mathbb{F}_q^m$, then for every $x$ the decoder outputs $f(x)$ with probability at least $1 - (q - 1)\delta$.

## Expansion

Statement prerequisites:

- [Minimum distance of q-ary Reed-Muller codes](minimum-distance-of-q-ary-reed-muller-codes.md)
- [Lagrange interpolant](../../../Analysis/approximation-theory/lagrange-interpolation/eval-interpolant.md)

## Sources

- S. Yekhanin, "Locally Decodable Codes", Foundations and Trends in Theoretical Computer Science 6(3), 2012, Section 2.2.1, Proposition 2.4 and its proof (applied with $d + 1 = q - 1$).
- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
- V. Guruswami, A. Rudra, M. Sudan, "Essential Coding Theory", draft book, 2019.
