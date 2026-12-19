# Configuration and ancestor count in the weak seed bank

Consider the [space-time urn](weak-seed-bank-urn.md) with $m\ge 1$ cells in a
window, $N\ge 1$ slots per cell and sample size $1\le n\le N$. At step $k$,
including the initial and any stopping step, the **configuration** is the vector
$X(k)=(X_1(k),\ldots,X_m(k))$ of occupied-slot counts: $X_i(k)$ counts the balls
in cell $k+i-1$. Its level is the number of ancestors

$$
A_N(k)=|X(k)|,\qquad |x|=\sum_{i=1}^m x_i.
$$

The configuration space is $S=\bigcup_{r=1}^n S_r$, where
$S_r=\{x\in\mathbb Z_{\ge 0}^m:|x|=r\}$. The initial configuration belongs to
$S_n$; for a sample from generation $0$ it is $(n,0,\ldots,0)$. The stopping
level is $S_1$.

## Depends on

- [Space-time urn for the weak seed bank](weak-seed-bank-urn.md)

## Proof depends on

None.

## Sources

- I. Kaj, S. M. Krone and M. Lascoux, *Coalescent Theory for Seed Bank Models*,
  [Journal of Applied Probability 38(2) (2001), 285–300](https://www2.math.uu.se/~ingekaj/papers).
  [Authors' version of 22 September 2000](https://www2.math.uu.se/~ingekaj/preprints/sb.pdf),
  §2, pp. 3–4 (initial counts and the unnumbered displays defining $A_N(k)$ and
  $S_r$), §3, p. 10, items 2–5 (configuration space and projection onto the count).
