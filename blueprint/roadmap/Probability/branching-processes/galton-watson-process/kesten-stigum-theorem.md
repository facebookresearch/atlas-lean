# The Kesten–Stigum theorem

Start a Galton–Watson tree from one root with offspring law $L$ on
$\mathbb N$, mean $1<m<\infty$, and
[extinction probability](extinction-prob.md) $q<1$.
Let $W$ be the almost-sure [limit of $Z_n/m^n$](galton-watson-martingale-w-n-z-n-m-n.md)
under its ordinary law $P$. With $0\log^+0=0$, the following are equivalent:

1. $\mathbb P(W=0)=q$;
2. $\mathbb EW=1$;
3. $\mathbb E[L\log^+L]<\infty$.

If these fail, $W=0$ almost surely, including on survival. Thus a finite
supercritical mean alone does not guarantee positive normalized growth
on survival.

## Depends on

- [The Galton–Watson martingale and limit](galton-watson-martingale-w-n-z-n-m-n.md)
- [Extinction probability](extinction-prob.md)

## Proof depends on

- [The size-biased tree](size-biased-galton-watson-measure-and-spine-deco.md)
- [Martingale-density decomposition](dichotomy-lemma-for-a-nonnegative-martingale-den.md)
- [Size-biased tree growth](spine-growth-lemma-log-moment-controls-w-n-under.md)
- [Extinction criterion](extinction-prob-eq-one-iff.md)

## Expansion

Let $Q$ be the size-biased law on unmarked trees, obtained by forgetting
the spine. The finite-level identities $Q|_{\mathcal F_n}=W_nP|_{\mathcal F_n}$
apply on the sigma-fields that generate the tree sigma-field. On that space
set $A=\{\limsup_n W_n=\infty\}$, a measurable event because each $W_n$ is
measurable. Ordinary martingale convergence gives $P(A)=0$ and
$\limsup_n W_n=W$ $P$-almost surely. Apply the linked density decomposition
with $W$ as a density only under $P$:

$$
Q=WP+\mathbf 1_A Q,\qquad \mathbb E_P W=1-Q(A).
$$

The second identity follows by taking total masses. The size-biased growth
lemma gives $Q(A)=0$ when $\mathbb E[L\log^+L]<\infty$, so $\mathbb E_P W=1$.
When that moment is infinite it gives $Q(A)=1$, so $\mathbb E_P W=0$ and
nonnegativity forces $W=0$ $P$-almost surely. It is the growth lemma, not the
general density decomposition, that rules out intermediate values of $Q(A)$.
The event $A$ uses the measurable limsup on the whole tree space; no value of
the $P$-almost-sure limit $W$ under $Q$ is needed.

Extinction forces $W=0$ wherever the limit is defined, because the population
is eventually zero. Separately, the linked martingale result gives
$P(W=0)\in\{q,1\}$. If the moment is finite, expectation one rules out
$P(W=0)=1$, so $P(W=0)=q$. Since extinction has probability $q$, it agrees
with $\{W=0\}$ up to $P$-null events, not necessarily on every tree. In the
infinite-moment case $P(W=0)=1>q$ and $\mathbb E_P W=0$, so both other
conditions fail. This proves the equivalences.

Poisson offspring of mean $m>1$ satisfies the moment condition because
$k\log k\le k^2$ for integers $k\ge1$ and its second moment is finite.
For an explicit failure example, put
$p_{2^j}=1/(j^2 2^j)$ for $j\ge1$, put the remaining mass at zero, and
put zero mass elsewhere. These masses sum to less than one,
$m=\sum_{j\ge1}j^{-2}\in(1,\infty)$, but

$$\mathbb E[L\log^+L]=\log2\sum_{j\ge1}j^{-1}=\infty.$$

Thus this is a supercritical law with positive survival probability yet
$W=0$ almost surely. It is not a finite truncation of a heavy tail used as
an argument for an infinite logarithmic moment.

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1, Kesten--Stigum statement and Corollary 5.7; Section 12.2, equations (12.5)--(12.7) and proof.
- R. Lyons, R. Pemantle and Y. Peres, "Conceptual proofs of L log L criteria for mean behavior of branching processes", Annals of Probability 23 (1995), 1125--1138, <https://doi.org/10.1214/aop/1176988176> (historical reference; the proof followed here is the textbook argument).
- H. Kesten and B. P. Stigum, "A limit theorem for multidimensional Galton--Watson processes", Annals of Mathematical Statistics 37 (1966), 1211--1223, <https://doi.org/10.1214/aoms/1177699266> (original reference).
