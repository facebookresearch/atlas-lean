# The size-biased Galton–Watson tree and its spine

Let $p_k=\mathbb P(L=k)$ be an offspring law on $\mathbb N$ with
$0<m=\mathbb EL<\infty$. Work on the
[labelled and marked tree spaces](ulam-harris-labelled-galton-watson-trees-and-pro.md),
with ordinary tree law $P=\mathrm{GW}$, finite-level sigma-fields
$\mathcal F_n$, and [martingale](galton-watson-martingale-w-n-z-n-m-n.md)
$W_n=Z_n/m^n$.
The size-biased offspring law is $\mathbb P(\widehat L=k)=kp_k/m$.

There exists a marked-tree law $Q_*$ obtained by giving each successive
spine vertex an independent $\widehat L$ number of children, choosing one
uniformly to continue the spine, and giving every nonspine child an
independent ordinary Galton–Watson descendant tree. All these choices are
independent except for the displayed parent-child construction.
For a finite truncation $t$ and a vertex $v$ at level $n$,

$$Q_*([t;v]_n)=m^{-n}P([t]_n),\qquad
 Q|_{\mathcal F_n}=W_nP|_{\mathcal F_n},$$

where $Q$ forgets the mark. Conditional on the unmarked first $n$ levels,
the spine vertex at level $n$ is uniform on its $Z_n$ vertices,
$Q_*$-almost surely. Such levels are nonempty since $\widehat L\ge1$.
The off-spine count $Z_n-1$ starts at zero and has Galton–Watson reproduction
with immigration $Y_n=\widehat L_n-1$ at level $n\ge1$.
The immigration sequence is iid and independent of all off-spine
reproduction. The distinguished individual itself is not an immigrant.

## Depends on

- [Labelled and marked Galton–Watson trees](ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [The Galton–Watson martingale](galton-watson-martingale-w-n-z-n-m-n.md)

## Proof depends on

- [Kolmogorov extension theorem](../../foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)

## Expansion

**Normalize and refine the marked cylinders.** Give each cylinder $[t;v]_n$ the proposed weight $m^{-n}P([t]_n)$. For each $t$ there are $Z_n(t)$ possible marks, so the total weight over all marked cylinders is $m^{-n}\mathbb E_P Z_n=1$. A truncation with $Z_n(t)=0$ contributes no marked cylinder.

To check consistency, fix $[t;v]_n$ and refine the tree to level $n+1$. For each unmarked refinement $t'$ of $t$, include one marked refinement for each child of $v$ in $t'$, and give each weight $m^{-(n+1)}P([t']_{n+1})$. If $P([t]_n)>0$, the sum of those weights over all refinements is

$$
m^{-(n+1)}P([t]_n)\,\mathbb E_P[\text{number of children of }v\mid [t]_n]
=m^{-n}P([t]_n),
$$

because the first $n$ levels do not reveal the offspring of the level-$n$ vertices. If $P([t]_n)=0$, every unmarked refinement also has zero ordinary mass, so consistency holds without conditioning on a null event.

**Realize the weights by the spine construction.** Use independent arrays of ordinary offspring variables and independent size-biased offspring and uniform choices along the spine. At a spine vertex with $k\ge1$ children, the likelihood for the specified offspring number and specified next child is $(kp_k/m)(1/k)=p_k/m$. Off-spine vertices have unchanged factors $p_k$. Multiplying below level $n$ uses $n$ spine factors and yields $m^{-n}P([t]_n)$. Forgetting the mark sums over $Z_n(t)$ choices and gives $Q([t]_n)=W_n(t)P([t]_n)$. Countable unions of cylinders then give the density on $\mathcal F_n$ only. On a cylinder of positive $Q$-mass, dividing the marked probability by the unmarked one gives $1/Z_n(t)$ for each mark. No uniform mark is chosen on an extinct level.

**Read off immigration.** The off-spine siblings of the next spine vertex are precisely the new immigrants at level $n$. Their number is $\widehat L_n-1$ and is iid across levels. The underlying array for ordinary reproduction can be drawn independently of the spine choices; the number of entries used to grow the off-spine population depends on the arrivals of immigrants. This distinction does not require independence of the realized off-spine population sizes from the immigration sequence. No supercriticality or moment assumption beyond $0<m<\infty$ is used for these finite-level identities.

## Sources

- R. Lyons and Y. Peres, [*Probability on Trees and Networks*](https://rdlyons.pages.iu.edu/prbtree/book.pdf), corrected edition of August 19, 2026, §12.1, printed pp. 414–416. Equations (12.1)–(12.3) give the marked cylinder weights, projection, and spine recursion; Figure 12.1 illustrates the construction, and Exercise 12.5 addresses the marked space. The discussion after the exercise identifies off-spine immigration. The calculations here concern only the finite-level laws, not the chapter's later limit results.
