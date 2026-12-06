# Exactness of complex interpolation

Let $(A_0,A_1)$ and $(B_0,B_1)$ be compatible complex Banach couples and let
$0<\theta<1$. Suppose one complex-linear map $T:A_0+A_1\to B_0+B_1$ satisfies
$T(A_j)\subseteq B_j$ and $\|Tx\|_{B_j}\le M_j\|x\|_{A_j}$ for all $x\in A_j$,
$j=0,1$, with $M_j\ge0$. Then $T$ maps $[A_0,A_1]_\theta$ into $[B_0,B_1]_\theta$,
and for every $a\in[A_0,A_1]_\theta$,

$$\|Ta\|_{[B_0,B_1]_\theta}\le M_0^{1-\theta}M_1^\theta\|a\|_{[A_0,A_1]_\theta}.$$

Positive powers of zero are zero.

## Proof sketch

Taking the infimum over decompositions in the sum norm gives
$\|T\|_{A_0+A_1\to B_0+B_1}\le\max(M_0,M_1)$. If both bounds are positive, for
$f\in\mathcal F(A)$ put $g(z)=\exp((z-\theta)\log(M_0/M_1))\,T f(z)$. The scalar
factor is bounded on the closed strip, and the endpoint restrictions of $T$ preserve
continuity and vanishing of the two boundary traces. Thus $g\in\mathcal F(B)$ and
$g(\theta)=Tf(\theta)$. Each boundary norm is at most
$M_0^{1-\theta}M_1^\theta\|f\|_{\mathcal F(A)}$; take the quotient infimum. If an
endpoint bound is zero, apply the positive-bound estimate with $M_j+\varepsilon$
for $j=0,1$ and let $\varepsilon\downarrow0$.

## Depends on

- [Compatible Banach couples](../compatible-banach-couple.md)
- [The sum norm of a Banach couple](../banach-couple-sum.md)
- [Complex interpolation spaces](interpolation-space.md)

## Proof depends on

- [Calderón’s strip-function space](strip-function-space.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [checked edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Theorem 4.1.2 and proof, printed p. 88.
