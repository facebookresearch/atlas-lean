# Divergence for period-normalized sphere quantities

For the period-normalized sphere and ball quantities in dimension one or
three, $S(u\mapsto F(u)\cdot u)=B(\operatorname{div}F)$.
In dimension three parameterize by
$g(r,\phi,\theta)=r(\cos\theta\sin\phi,\sin\theta\sin\phi,\cos\phi)$.
Writing $u=g(1,\phi,\theta)$, $e_\phi=\partial_\phi u$ and
$e_\theta=(-\sin\theta,\cos\theta,0)$, the pullback flux components are
$r^2\sin\phi\,F(g)\cdot u$, $r\sin\phi\,F(g)\cdot e_\phi$,
and $rF(g)\cdot e_\theta$. Their coordinate divergence is
$r^2\sin\phi(\operatorname{div}F)(g)$ by the chain and trigonometric derivative rules.
The angular faces cancel by the genuine $2\pi$ period, the polar faces
vanish by $\sin0=\sin\pi=0$, and the inner radial face vanishes. The outer
face gives the stated sphere flux. The one-dimensional case is endpoint FTC.

## Depends on

- [Period-normalized sphere quantities](sphere-quantity.md)
- [Ball quantities from spherical shells](ball-quantity.md)
- [Period-normalized trigonometric data](period-data.md)

## Proof depends on

- [The endpoint divergence identity for coordinate boxes](box-divergence.md)
- [Fubini for order-free interval quantities](../quantity-calculus/fubini.md)

## Sources

- A. Kock and G. E. Reyes, “Some calculus with extensive quantities: wave equation”,
  *Theory and Applications of Categories* 11(14) (2003), 321–336, §5, divergence argument, with the endpoint normalizations its boundary cancellation uses.
  [Published article](https://users-math.au.dk/kock/korey7.pdf).
