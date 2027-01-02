# Minimum-payoff safety value

For $t\le 0$, use the signal spaces $\mathcal U_t,\mathcal D_t$ on $[t,0]$ and the class $\Gamma_t$ of nonanticipative disturbance strategies. We use the almost-everywhere prefix convention of Mitchell, Bayen and Tomlin for nonanticipation. In Choi et al.'s safety game the nonempty compact control and disturbance sets $U\subseteq\mathbb R^m$, $D\subseteq\mathbb R^p$ are also convex. The autonomous field $f:\mathbb R^n\times U\times D\to\mathbb R^n$ is bounded and Lipschitz in the state. Use their solution convention: each pair of measurable inputs determines a unique trajectory $X^{u,d}_{x,t}$ starting from $x\in\mathbb R^n$ at $t$, with $\dot X=f(X,u,d)$ almost everywhere.

Let $\ell:\mathbb R^n\to\mathbb R$ be bounded and Lipschitz. The constraint is $L=\{x:\ell(x)\ge 0\}$, so zero margin is allowed. The control seeks to make the smallest margin on the trajectory as large as possible:

$$
J(x,t,u,d)=\min_{s\in[t,0]}\ell(X^{u,d}_{x,t}(s)),\qquad
V(x,t)=\inf_{\gamma\in\Gamma_t}\sup_{u\in\mathcal U_t} J(x,t,u,\gamma[u]).
$$

At $t=0$ the payoff is $\ell(x)$. The time minimum includes both endpoints even when $L$ is empty or all of $\mathbb R^n$.

We use the infimum and supremum convention of the appendix of Choi et al., (21), at zero discount. In the **attained** formulation (4), each inner maximum over controls exists and the outer minimum over strategies exists. These extrema are part of what is meant here by the attained formulation; their existence is not derived here from compactness or convexity of $U$ and $D$.

## Depends on

- [Nonanticipative disturbance strategies in a differential game](nonanticipative-disturbance-strategies.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Greatest lower bound of a subset](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

## Sources

- For the strategy convention: I. M. Mitchell, A. M. Bayen and C. J. Tomlin, [*A time-dependent Hamilton–Jacobi formulation of reachable sets for continuous dynamic games*](https://www.cs.ubc.ca/~mitchell/Papers/publishedIEEEtac05.pdf), IEEE Transactions on Automatic Control 50 (2005), §II-A, p. 948, definition of $\Gamma(t)$.
- J. J. Choi, D. Lee, K. Sreenath, C. J. Tomlin and S. L. Herbert, *Robust control barrier–value functions for safety-critical control*, [authors' version, arXiv:2104.02808v2](https://arxiv.org/pdf/2104.02808v2), §II-A–B, (1)–(4), §III, Definition 2 and the zero-discount case after (11), Appendix, proof of Theorem 2, (21). [IEEE CDC 2021 edition](https://doi.org/10.1109/CDC45484.2021.9683085) (not read; unverified).
