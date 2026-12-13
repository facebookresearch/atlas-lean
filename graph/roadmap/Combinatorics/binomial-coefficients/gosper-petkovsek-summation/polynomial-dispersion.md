# Dispersion of two polynomials

The dispersion of two nonzero polynomials $a, b \in K[k]$ is the largest nonnegative integer shift $h$ for which $a(k)$ and $b(k + h)$ share a nonconstant factor, or $-\infty$ when no such shift exists.

Let $K$ be a field of characteristic $0$ and let $a, b \in K[k]$ be nonzero polynomials. The **dispersion** of the ordered pair $(a, b)$ is

$$
\operatorname{disp}(a, b) = \sup \bigl\{ h \in \mathbb{N} : \deg \gcd(a(k),\, b(k + h)) \ge 1 \bigr\} \in \mathbb{N} \cup \{-\infty\},
$$

with the convention $\sup \emptyset = -\infty$. The integers $h \in \mathbb{N}$ for which $\deg \gcd(a(k), b(k + h)) \ge 1$ are precisely the nonnegative integer roots of the Sylvester resultant

$$
R(h) = \operatorname{Res}_k\bigl(a(k),\, b(k + h)\bigr) \in K[h].
$$

Because $K$ has characteristic $0$ and $a, b$ are nonzero, $R(h)$ is a nonzero polynomial in $h$ (its leading term in $h$ is nonzero, of degree $\deg a \cdot \deg b$), so it has only finitely many roots and the supremum over $\mathbb{N}$ is either finite or $-\infty$. In particular, $\operatorname{disp}(a, b) = -\infty$ if and only if $\gcd(a(k), b(k + h)) = 1$ for every $h \in \mathbb{N}$. Note that dispersion is order-sensitive: in general $\operatorname{disp}(a, b) \neq \operatorname{disp}(b, a)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. A. Abramov, "On the summation of rational functions," *USSR Comput. Math. Math. Phys.* 11 (1971), no. 4, 324–330, <https://doi.org/10.1016/0041-5553(71)90024-3>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 5 (§5.3), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5 (§5.4), <https://doi.org/10.1007/978-3-7091-0445-3>.
