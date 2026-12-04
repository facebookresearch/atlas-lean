# The wave equation in dimensions 1, 2 and 3

Work in a cartesian closed category with finite limits and a commutative
$R$ supporting the SDG differential calculus. Assume the order-free
integration axiom: every $f:R\to R$ has a unique primitive zero at zero.
Assume trigonometric maps with $\cos^2+\sin^2=1$, $\cos'=-\sin$,
$\sin'=\cos$, and specified $\pi$ with $\cos\pi=-1$, $\cos0=1$, as in
Kock–Reyes. The extensive-quantity modules are Euclidean and inherit this
integration. No order relation on $R$ is assumed.

For $n=1$, set $S=\delta_1+\delta_{-1}$; for $n=3$, let $S$ be the spherical
quantity
$$
\langle S,f\rangle=\int_0^{2\pi}\int_0^\pi
 f(\cos\theta\sin\phi,\sin\theta\sin\phi,\cos\phi)\sin\phi\,d\phi\,d\theta.
$$
For $H_t(x)=tx$, write $S^t=(H_t)_*S$, $S_t=t^{n-1}S^t$,
$B=\int_0^1S_u\,du$, $B^t=(H_t)_*B$, and $B_t=t^nB^t$.
With distributional $\Delta=\sum_i\partial_i^2$, the following quantities
solve $\ddot Q=\Delta Q$:

- In dimension one, $Q(t)=S^t$ has initial state $(2\delta_0,0)$ and
  $Q(t)=B_t$ has initial state $(0,2\delta_0)$.
- In dimension three, $Q(t)=S^t+t^2\Delta B^t$ has state
  $(4\pi\delta_0,0)$ and $Q(t)=tS^t$ has state $(0,4\pi\delta_0)$.
- In dimension two, push these two three-dimensional solutions forward by
  the orthogonal projection $p:R^3\to R^2$; their states are again
  $(4\pi\delta_0,0)$ and $(0,4\pi\delta_0)$.

Projection commutes with $\Delta$ and time differentiation. These are the
fundamental solutions specified by the source, not existence or uniqueness
for arbitrary initial data and not a density-kernel formula requiring
square roots or order.

## Depends on

- [Distributions as extensive quantities](distributions-synthetic.md)
- [The derivative of a map of the line](../../kock-lawvere-axiom/the-kock-lawvere-axiom/derivative.md)

## Proof depends on


## Sources

- A. Kock and G. E. Reyes, "Some calculus with extensive quantities: wave
  equation", *Theory and Applications of Categories* 11(14) (2003), 321–336,
  §1 hypotheses, §4 sphere and ball definitions, Theorem 6.1 and equations (13)–(16), Theorems 7.1–7.3, with Proposition 2.2 for projection. [Journal-formatted article](https://users-math.au.dk/kock/korey7.pdf).
