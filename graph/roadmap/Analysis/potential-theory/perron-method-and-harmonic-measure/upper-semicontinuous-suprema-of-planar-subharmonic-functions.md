# Upper semicontinuous suprema of planar subharmonic functions

Let $U\subseteq\mathbb C$ be open and let $(u_\alpha)$ be a family of subharmonic functions $U\to\mathbb R\cup\{-\infty\}$. Form their pointwise supremum $v(z)=\sup_\alpha u_\alpha(z)$.

For a finite family, $v$ is subharmonic. For an infinite family, $v$ is subharmonic provided it never takes the value $+\infty$ and $\{z\in U:v(z)<a\}$ is open in $U$ for every real $a$. This upper semicontinuity condition is on the supremum itself; the conclusion does not replace it by a regularized function.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): subharmonicity here means upper semicontinuity and comparison on each closed disc contained in the open set.
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): in the comparison test, a real function harmonic inside the disc and continuous on its closure that majorizes the boundary values must majorize the interior values.

## Proof depends on

- [Topological space](../../../Topology/topological-spaces/topological-space.md): for a finite family the strict sublevel set of the supremum is the intersection of the corresponding strict sublevel sets, hence open.
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): let $M_r(w)$ denote the normalized upper Darboux mean of $w$ on a circle about $p$ whose closed disc lies in $U$. For each index, $u_\alpha(p)\le M_r(u_\alpha)\le M_r(v)$ by subharmonicity and monotonicity. Taking the supremum only on the left gives $v(p)\le M_r(v)$; the extended-real sub-mean criterion then gives subharmonicity. The mean may be $-\infty$.

## Expansion

Attach the extended-real circle sub-mean characterization used in Lebl, §7.4.1, Theorem 7.4.3, p. 189, in the proof of Proposition 7.4.7, p. 192.

## Related topics

- [Max](../subharmonic-functions/max.md): the two-function continuous, real-valued case also yields a continuous maximum.
- [Harmonicity of the lower Perron envelope](harmonicity-of-the-lower-perron-envelope.md): the Perron family is selected by boundary data; its harmonicity result does not assert that an arbitrary supremum is harmonic.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=192), v1.10 (November 5, 2026), §7.4.1, Proposition 7.4.7 and its proof, printed p. 192. The printed proof uses the circle sub-mean characterization of [Theorem 7.4.3, p. 189](https://www.jirka.org/ca/ca.pdf#page=189). For the disc-comparison definition see [Definition 7.4.1, pp. 187–188](https://www.jirka.org/ca/ca.pdf#page=187).
