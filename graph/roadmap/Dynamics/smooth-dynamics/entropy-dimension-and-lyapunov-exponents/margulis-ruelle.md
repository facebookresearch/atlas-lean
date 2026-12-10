# Margulis–Ruelle inequality (planar case)

Let $T$ be a $C^2$ diffeomorphism of the
Euclidean plane $\mathbb{R}^2$, that is, a $C^2$ map with a $C^2$ two-sided inverse. Let
$K \subseteq \mathbb{R}^2$ be a compact set with $T(K) = K$, and let $\mu$ be an ergodic
$T$-invariant Borel probability measure on $\mathbb{R}^2$ with
$\mu(\mathbb{R}^2 \setminus K) = 0$. Write $h_\mu(T)$ for the Kolmogorov–Sinai entropy of $T$
with respect to $\mu$, and $\lambda_1(x)$ and $\lambda_2(x)$ for the upper and lower Lyapunov
exponents of $T$ at $x$. Then

$$h_\mu(T) \le \max(0, \int \lambda_1 \, d\mu) + \max(0, \int \lambda_2 \, d\mu).$$

## Expansion

Derived here, not stated by the cited sources: counting the cells reached by a small square gives the upper bound. Work on the compact invariant support set $K$ with the restricted probability. For a linear map $A$ of the plane write $D(A)=\max(1,\sigma_1(A))\max(1,\sigma_2(A))$, where $\sigma_i$ are singular values. A contracting direction costs a bounded number of cells, not a negative amount of information.

Fix the iterate $S=T^n$ **before** choosing a mesh. Partition $K$ by half-open dyadic squares of side $\delta$, keeping their nonempty intersections with $K$. For all sufficiently small $\delta$ and every $x,y$ in the same atom, $S(y)-S(x)$ differs from $DS_x(y-x)$ by at most $\sqrt{2}\delta$: integrate the derivative along the segment, using its uniform continuity on a compact neighbourhood of $K$. Thus $S$ carries this atom into a translate of the $\sqrt{2}\delta$-neighbourhood of the ellipse $DS_x B(0,\sqrt{2}\delta)$. Every whole grid square it meets lies in one further $\sqrt{2}\delta$-neighbourhood. In the principal axes this last set is contained in a rectangle of side lengths at most $2\sqrt{2}\delta(\sigma_i(DS_x)+2)$. Divide its area by $\delta^2$: the number of possible next squares is at most $C D(DS_x)$ with an absolute constant $C$, independent of $n$. This bound holds for **every** $x$ in the starting atom.

For this partition $P$, the next-square entropy conditional on an atom is at most the logarithm of the number of possibilities. Integrating the bound and using the chain rule (conditioning on the whole observed past costs no more than conditioning on the last square) gives

$$h_\mu(S,P)\le H_\mu(S^{-1}P\mid P)\le \log C+\int_K\log D(DT^n_x)\,d\mu(x).$$

The right side is independent of the mesh. The dyadic partitions refine and generate the Borel sets of $K$ modulo completion, so their rates approach $h_\mu(T^n)$. Divide by $n$ and use $h_\mu(T^n)=n h_\mu(T)$. The integrand divided by $n$ tends almost everywhere to the sum of the positive parts of the two exponents, by singular-value growth. It is between zero and $2\log^+\sup_K\|DT\|$, so dominated convergence applies. Ergodicity makes the two exponents constant almost everywhere. This proves the displayed inequality, not an equality: for $T(x,y)=(2x,y/2)$ the unit point mass at the origin has zero entropy and one positive exponent $\log 2$.

## Sources

- David Ruelle, *An inequality for the entropy of differentiable maps*, Bol. Soc. Brasil. Mat. 9 (1978), no. 1,
  83–87, DOI 10.1007/bf02584795.
- G. A. Margulis (1968, unpublished).
- Oliver Knill, *Some Fundamental Theorems in Mathematics* (2023), §103 (Diffeomorphisms; the Margulis–Ruelle inequality is stated after the theorem),
  <https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf>.
- Problem `margulis_ruelle` of the lean-eval benchmark.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=135), M2 course, Université Paris-Saclay, preliminary version for 2026–2027 (read 10 December 2026), §5.3, Theorem 5.8 and Lemmas 5.9–5.10, pp. 135–138: the inequality for a $C^2$ diffeomorphism of a torus, proved by counting the cells of a small separated set that an iterate of one cell meets. See also [Ruelle, Theorem 2(b) and §2, pp. 84–87](https://www.ihes.fr/~/ruelle/PUBLICATIONS/%5B51%5D.pdf#page=2), for the bound for $C^1$ maps of compact manifolds and its proof through exterior powers.
