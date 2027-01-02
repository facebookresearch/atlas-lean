# Least-restrictive switching with an infinite-horizon safety function

Fisac et al. consider $\dot x=f(x,u,d)$ on $\mathbb R^n$ with nonempty compact input sets $U\subseteq\mathbb R^m$, $D\subseteq\mathbb R^p$ and a compact disturbance bound $\widehat D(x)\subseteq D$ at each state. Their field is bounded and uniformly continuous, Lipschitz in $x,d$ for each $u$, with $f(x,u,d)=g(x,u)+h(d)$ for maps $g:\mathbb R^n\times U\to\mathbb R^n$ and $h:D\to\mathbb R^n$ with $h$ injective. A Lipschitz margin $\ell:\mathbb R^n\to\mathbb R$ describes the closed constraint $K=\{x:\ell(x)\ge 0\}$.

For a measurable control $u:[0,\infty)\to U$, the measurable disturbance response $\beta[u]:[0,\infty)\to D$ must respect $\widehat D$ along the resulting trajectory $X_x^{u,\beta[u]}$ from $x$. Write $\mathcal B$ for the admissible nonanticipative strategies. Our convention is to require agreement of the responses almost everywhere on $[0,s]$ whenever the controls agree almost everywhere there, for every $s\ge 0$. The display before (6) instead prints $\tau\ge 0$ on both sides of its implication. In the setting where the game is well defined, (5)–(6) give the infinite-horizon safety function

$$
W(x)=\inf_{\beta\in\mathcal B}\sup_{u(\cdot)}\inf_{s\ge 0}
\ell\bigl(X_x^{u,\beta[u]}(s)\bigr).
$$

Use this rule where the value is real and the disturbance sets are nonempty. Given a learned policy $\pi:\mathbb R^n\to U$ and a safety policy $\kappa^*:\mathbb R^n\to U$, the switching law in (8) is

$$
\kappa(x)=\begin{cases}
\pi(x)& W(x)>0,\\
\kappa^*(x)& W(x)\le 0.
\end{cases}
$$

At points of differentiability of $W$, Definition 4 specifies the safety action by a choice from

$$
\underset{u\in U}{\operatorname{argmax}}\ \min_{d\in\widehat D(x)}
\nabla W(x)\cdot f(x,u,d).
$$

## Expansion

- Specify admissibility for state-dependent bounds and existence of trajectories. Distinguish the infinite-time infimum in (5) from the finite-horizon problem (7a)–(7b), with terminal margin $\ell$.
- Separate the discriminating kernel in Definition 3 from its value characterization in Proposition 3. Account for attainment at zero and for the passage from strategy-dependent controls to a single feedback policy.
- For invariance, specify a safety action at nonsmooth points and the solution concept for the switched system. Distinguish (8) from intervention at a positive threshold: Proposition 4 concerns robust controlled invariance of superlevel sets, not a prescription for a positive switching threshold.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Nonanticipative disturbance strategies in a differential game](nonanticipative-disturbance-strategies.md)
- [Greatest lower bound of a subset](../../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

## Sources

- J. F. Fisac, A. K. Akametalu, M. N. Zeilinger, S. Kaynama, J. Gillula and C. J. Tomlin, *A general safety framework for learning-based control in uncertain robotic systems*, [authors' version, arXiv:1705.01292v3](https://arxiv.org/pdf/1705.01292v3), §II, (1)–(5) for the model and margin, §III, (6)–(8), Definitions 3–4 and Propositions 3–4 for the game and switching law. [IEEE Transactions on Automatic Control 64 (2019), §III](https://doi.org/10.1109/TAC.2018.2876389) (not read; unverified).
