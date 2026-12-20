# Montel compactness for uniformly bounded holomorphic functions in several variables

Let $U\subseteq\mathbb C^n$ be open. Suppose $f_k:U\to\mathbb C$ are holomorphic and there is a finite $M$ with $|f_k(z)|\le M$ for every $k$ and $z\in U$. There are strictly increasing indices $k_j$ and a holomorphic function $f:U\to\mathbb C$ such that $f_{k_j}$ converges uniformly to $f$ on every compact subset of $U$. The same subsequence works for all the compact sets; $U$ need not be connected.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): each $f_k$ is complex differentiable at every point of $U$.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): on each nonempty compact $K\subset U$ the conclusion is $\sup_{z\in K}|f_{k_j}(z)-f(z)|\to0$.

## Proof depends on

- [Cauchy estimate for the first derivative on a ball](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-fderiv-le-of-forall-mem-closed-ball.md): for each $p\in U$ take $r>0$ with $\overline B(p,2r)\subset U$. For $x\in B(p,r)$ the closed radius-$r$ ball about $x$ also lies in $U$, so $\|Df_k(x)\|\le M/r$ for every $k$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): on $B(p,r)$ this gives the common Lipschitz bound $M/r$. Indeed, along the segment from $x$ to $y$, multiply $f_k$ by a unit scalar making its endpoint difference real and nonnegative and apply the theorem to its real part. The derivative along the segment is bounded in modulus by $(M/r)\|y-x\|$.
- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md): if $U$ is nonempty, enumerate its countable dense set of points with rational real and imaginary coordinates. At each successive point extract a subsequence of the preceding one whose values converge there, using compactness of the closed disc of radius $M$ in $\mathbb C$. Taking the $j$-th index of the $j$-th nested subsequence gives a strictly increasing diagonal subsequence converging at every point of the dense set. If $U$ is empty the conclusion is immediate.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): $\mathbb C$ and $\mathbb C^n$, viewed as $\mathbb R^2$ and $\mathbb R^{2n}$, are finite-dimensional real normed spaces. So the closed disc of radius $M$ in $\mathbb C$, used in the diagonal extraction, is compact, and so is every closed ball of $\mathbb C^n$; in particular each point of $U$ has a compact neighborhood inside $U$.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): given $\varepsilon>0$ and compact $K\subset U$, the local Lipschitz bound gives each $p\in K$ a neighborhood and a nearby point $q$ of the dense set such that $|f_k(x)-f_k(q)|<\varepsilon/3$ for every $x$ in that neighborhood and every $k$. Finitely many such neighborhoods cover $K$. The diagonal subsequence is Cauchy at the finitely many corresponding $q$, so two late terms differ by less than $\varepsilon$ everywhere on $K$. Completeness of $\mathbb C$ gives a pointwise limit, and the uniform Cauchy bound gives uniform convergence to it on $K$.
- [Weierstrass convergence theorem in several variables](../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md): every point has a compact neighborhood inside $U$. The convergence just proved is therefore locally uniform, and the limit is holomorphic.

## Related topics

- [Montel's theorem](montel.md): the plane theorem allows a locally uniform bound. The assertion here uses one bound on $U$ but allows several complex variables.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=26), v4.5 (December 9, 2026), §1.2. The several-variable compactness statement is posed as an exercise in Exercise 1.2.15, printed p. 26. The hint calls for the one-variable argument; see Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=154), v1.10 (November 5, 2026), Theorem 6.2.2, p. 154, and the subsequence arguments in §6.1 (Proposition 6.1.2, Theorem 6.1.6 and Corollary 6.1.8), pp. 149–153.
