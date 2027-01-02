# Upper semicontinuous suprema of planar subharmonic functions

Let $U\subseteq\mathbb C$ be open and let $(u_\alpha)$ be a family of subharmonic functions $U\to\mathbb R\cup\{-\infty\}$. Form their pointwise supremum $v(z)=\sup_\alpha u_\alpha(z)$.

For a finite family, $v$ is subharmonic. For an infinite family, $v$ is subharmonic provided it never takes the value $+\infty$ and $\{z\in U:v(z)<a\}$ is open in $U$ for every real $a$. This upper semicontinuity condition is on the supremum itself; the conclusion does not replace it by a regularized function.

## Depends on

- [Extended-real subharmonicity by comparison on closed discs](../uniqueness-and-growth-of-harmonic-functions/upper-circle-means-and-removal-on-the-zero-set/harmonic-majorants-on-closed-discs.md)
- [Indexed supremum of the values $u_\alpha(z)$ at a fixed point $z$](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/indexed-suprema-from-set-suprema/indexed-suprema-from-set-suprema.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): suprema in $[-\infty,+\infty]$, with $\sup\varnothing=-\infty$.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): subharmonicity here means upper semicontinuity and comparison on each closed disc contained in the open set.
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): in the comparison test, a real function harmonic inside the disc and continuous on its closure that majorizes the boundary values must majorize the interior values.

## Proof depends on

- [Topological space](../../../Topology/topological-spaces/topological-space.md): for a finite family the strict sublevel set of the supremum is the intersection of the corresponding strict sublevel sets, hence open.
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): let $M_r(w)$ denote the normalized upper Darboux mean of $w$ on a circle about $p$ whose closed disc lies in $U$. For each index, $u_\alpha(p)\le M_r(u_\alpha)\le M_r(v)$ by subharmonicity and monotonicity. Taking the supremum only on the left gives $v(p)\le M_r(v)$; the extended-real sub-mean criterion then gives subharmonicity. The mean may be $-\infty$.
- [Upper Darboux integral for bounded-above interval data](../uniqueness-and-growth-of-harmonic-functions/upper-circle-means-and-removal-on-the-zero-set/upper-darboux-integral.md): the integral in the normalized circle mean $M_r$.
- [Extended-real circle sub-mean characterization](../uniqueness-and-growth-of-harmonic-functions/upper-circle-means-and-removal-on-the-zero-set/local-circle-submean-test.md): subharmonicity of an upper semicontinuous function from local circle sub-means.

## Expansion

Monotonicity of the normalized upper Darboux circle mean for bounded-above functions with values in $[-\infty,\infty)$, including the case of a mean equal to $-\infty$.

## Related topics

- [Max](../subharmonic-functions/max.md): the two-function continuous, real-valued case also yields a continuous maximum.
- [Harmonicity of the lower Perron envelope](harmonicity-of-the-lower-perron-envelope.md): the Perron family is selected by boundary data; its harmonicity result does not assert that an arbitrary supremum is harmonic.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=192), v1.10 (November 5, 2026), §7.4.1, Proposition 7.4.7 and its proof, printed p. 192. The printed proof uses the circle sub-mean characterization of [Theorem 7.4.3, p. 189](https://www.jirka.org/ca/ca.pdf#page=189). For the disc-comparison definition see [Definition 7.4.1, pp. 187–188](https://www.jirka.org/ca/ca.pdf#page=187).
