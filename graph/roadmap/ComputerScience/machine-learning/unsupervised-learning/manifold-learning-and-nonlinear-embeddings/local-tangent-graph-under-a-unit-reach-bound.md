# Local tangent graph under a unit reach bound

**Lemma (Fefferman–Mitter–Narayanan, Lemma 5).** Let $d\ge 1$, and let $M$ be a compact, embedded, boundaryless $d$-dimensional $C^2$ submanifold of a real Hilbert space $\mathcal H$ of dimension greater than $d$, with $0\in M$. Suppose every point of $\mathcal H$ at distance less than $1$ from $M$ has a unique nearest point in $M$. Write $T=T_0M$ for the tangent space at $0$, and write $B_E(0,s)$ for the radius-$s$ ball in a normed space $E$. There are radii $0<b_d<a_d$ depending only on $d$ and a continuously differentiable map $f:B_T(0,a_d)\to T^\perp$ with Lipschitz derivative and $f(0)=0$ such that, for $\Gamma=\{u+f(u):u\in B_T(0,a_d)\}$,

$$
M\cap B_{\mathcal H}(0,b_d)=\Gamma\cap B_{\mathcal H}(0,b_d).
$$

**Proof idea.** The growing-patch argument first supplies a graph contained in $M$. If a point of $M$ outside the graph lay sufficiently close to $0$, then along the segment from $0$ to that point the distances to the graph and to the other part of $M$ in the comparison ball would switch order. At a tie there would be two distinct nearest points at distance less than $1$, contradicting the reach hypothesis.

## Depends on

None.

## Sources

- C. Fefferman, S. Mitter and H. Narayanan, *Testing the manifold hypothesis*, Journal of the American Mathematical Society 29(4) (2016), Sections 3.3–3.4 and Section 3.6, Lemma 5 and its proof (arXiv:1310.0425v2, pp. 10–11 for Lemma 5). <https://doi.org/10.1090/jams/852>
