# Scott-Nowak learning of minimum volume sets

Minimum-volume set estimation by empirical mass constraints over a class of sets enjoys finite-sample guarantees on mass and volume, and a structural risk minimization version achieves the target mass level asymptotically with optimal volume.

**Theorem (Scott–Nowak).** Let $P$ be an unknown probability measure and $\mu$ a known reference measure on $\mathbb R^d$, fix $\alpha\in(0,1)$, and let $\mathcal G$ be a class of measurable sets containing at least one set $G$ with $P(G)\ge\alpha$. Suppose that with probability at least $1-\delta$, $\sup_{G\in\mathcal G}|P_n(G)-P(G)|\le\phi_n(\delta)$, where $P_n$ is the empirical measure of $n$ i.i.d. samples (for a VC class of dimension $V$, $\phi_n(\delta)=O(\sqrt{(V\log n+\log(1/\delta))/n})$). Let $\hat G_n\in\mathcal G$ satisfy $P_n(\hat G_n)\ge\alpha-\phi_n(\delta)$ and

$$
\mu(\hat G_n)\le\inf\{\mu(G):G\in\mathcal G,\ P_n(G)\ge\alpha-\phi_n(\delta)\}+\gamma_n
$$

(an exact minimizer when $\gamma_n=0$; a measurable near-minimizer exists whenever the constraint set is nonempty). Then with probability at least $1-\delta$ the constraint set is nonempty and

$$
P(\hat G_n)\ge\alpha-2\phi_n(\delta)\qquad\text{and}\qquad\mu(\hat G_n)\le\inf\{\mu(G):G\in\mathcal G,\ P(G)\ge\alpha\}+\gamma_n.
$$

Moreover, for the structural risk minimization rule over a nested sequence of classes satisfying the source's conditions (uniform deviation bounds with summable failure probabilities and vanishing approximation error in volume), almost surely $\liminf_nP(\hat G_n)\ge\alpha$ and $\mu(\hat G_n)\to\inf\{\mu(G):P(G)\ge\alpha\}$. Exact convergence $P(\hat G_n)\to\alpha$ is not claimed and can fail (for a point mass, attainable masses are only $0$ and $1$).

## Expansion

On the event of the uniform deviation bound, every $G\in\mathcal G$ with $P(G)\ge\alpha$ satisfies $P_n(G)\ge\alpha-\phi_n$, so the empirical constraint set is nonempty and $\mu(\hat G_n)$ is at most the population constrained infimum plus $\gamma_n$. Feasibility of $\hat G_n$ and the deviation bound give $P(\hat G_n)\ge\alpha-2\phi_n$. For SRM, add a complexity penalty and union bound over the nested classes, then use the approximation property and Borel–Cantelli for the almost sure lower mass guarantee and volume convergence.

## Depends on

None.

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](../../pac-learning/sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vapnik-chervonenkis-inequality.md)

## Sources

- C. D. Scott and R. D. Nowak, *Learning minimum volume sets*, Journal of Machine Learning Research 7 (2006), main theorems on MV-ERM, MV-SRM and dyadic trees. [https://jmlr.org/papers/v7/scott06a.html](https://jmlr.org/papers/v7/scott06a.html)
