# Alexander-Gardner-Jones topological index of the Evans function

For a travelling wave of a reaction-diffusion system, the number of eigenvalues enclosed by a positively oriented contour equals the winding number of the Evans function along it, which Alexander, Gardner and Jones identify with a Chern number; this gives stability of fast FitzHugh-Nagumo pulses.

Let $u_t = B u_{xx} + F(u)$ with $u(x,t) \in \mathbb{R}^n$, $x \in \mathbb{R}$, $B$ diagonal with nonnegative entries and $F$ smooth, and let $\phi(x + ct)$ be a travelling wave converging exponentially to rest states $u_\pm$ as $x + ct \to \pm\infty$. Let $L$ be the linearization about $\phi$ in the moving frame on $L^2(\mathbb{R};\mathbb{R}^n)$, let $\Omega \subset \mathbb{C}$ be a simply connected open set disjoint from the essential spectrum of $L$ on which the asymptotic eigenvalue problems at $u_\pm$ have a consistent splitting, and let $E : \Omega \to \mathbb{C}$ be the Evans function, which is analytic on $\Omega$ and vanishes exactly at the eigenvalues of $L$ in $\Omega$, the order of each zero being the algebraic multiplicity of the eigenvalue.

**Theorem (Alexander, Gardner and Jones, 1990).** Under the hypotheses above, let $K \subset \Omega$ be a simple closed piecewise smooth curve, oriented counterclockwise, on which $E$ has no zero. Then the number $N(K)$ of eigenvalues of $L$ in the interior of $K$, counted with algebraic multiplicity, satisfies

$$
N(K) = \frac{1}{2\pi i} \oint_K \frac{E'(\lambda)}{E(\lambda)}\, d\lambda = c_1\big(\mathcal{U}(K)\big) ,
$$

where $\mathcal{U}(K)$ is the augmented unstable bundle over the sphere obtained from the closed region bounded by $K$, and $c_1$ is its first Chern number with the orientation induced by $K$. The count $N(K)$ is unsigned; traversing $K$ clockwise changes the sign of the winding integral and of the oriented Chern number, while $N(K)$ is unchanged. Computing this Chern number in a singular limit, the authors show that for all sufficiently small $\varepsilon > 0$ the fast travelling pulse of the FitzHugh-Nagumo equation has no eigenvalue with positive real part, so its only eigenvalue in the closed right half-plane is the simple translation eigenvalue $0$.

## Depends on

None.

## Proof depends on

- [Argument principle for a simple closed curve](../../../../Analysis/complex-analysis/cauchy-theory/argument-principle/argument-principle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Evans function on a consistent-splitting domain, its analyticity and the identification of zero orders with algebraic multiplicities.
2. Augmented unstable bundle over a closed contour and the equality of its first Chern number with the winding number of the Evans function.
3. Singular-limit computation of the index for the fast FitzHugh-Nagumo pulse.

## Sources

- [J. Alexander, R. Gardner and C. Jones, *A topological invariant arising in the stability analysis of travelling waves*, J. Reine Angew. Math. 410 (1990), 167-212](https://doi.org/10.1515/crll.1990.410.167)
