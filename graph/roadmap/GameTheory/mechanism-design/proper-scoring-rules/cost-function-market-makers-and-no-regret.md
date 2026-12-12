# Abernethy–Chen–Vaughan: cost-function market makers via convex duality

For securities with bounded payoffs over a large outcome space, cost functions with path independence, instantaneous prices, information incorporation, no arbitrage and expressiveness are exactly conjugates of strictly convex functions on the hull of payoffs; worst-case loss is the conjugate's range, and pricing coincides with follow-the-regularized-leader.

**Theorem (Abernethy, Chen and Vaughan, 2013).** Let $O$ be an outcome space and $\rho:O\to\mathbb R^K$ a payoff map for $K$ securities, with $\rho(O)$ bounded and closed, and let $H=H(\rho(O))$ be its convex hull, which is compact. A cost-function market maker uses $C:\mathbb R^K\to\mathbb R$: when the outstanding quantity vector is $q$, a bundle $r$ costs $C(q+r)-C(q)$; path independence of bundle prices (Condition 1) yields such a $C$. Consider the conditions: (2) $C$ is continuous and differentiable everywhere; (3) $C(q+2r)-C(q+r)\ge C(q+r)-C(q)$ for all $q,r$; (4) for all $q,r$ some $o\in O$ has $C(q+r)-C(q)\ge r\cdot\rho(o)$; (5) for every distribution $p$ on $O$ and every $\epsilon>0$ some $q$ has $\|\nabla C(q)-\mathbb E_{o\sim p}\rho(o)\|<\epsilon$.

1. Under (2)–(5), $C$ is convex and the closure of $\{\nabla C(q):q\in\mathbb R^K\}$ equals $H$. Conversely, every convex differentiable $C$ with this property satisfies (2)–(5).
2. Every closed $C$ satisfying (2)–(5) has the form $C(q)=\sup_{x\in\mathrm{relint}\,H}(x\cdot q-R(x))$ for some strictly convex $R$. Conversely, if $R:H\to\mathbb R$ is continuous and strictly convex on all of $H$, then its conjugate $C(q)=\max_{x\in H}(x\cdot q-R(x))$ satisfies (2)–(5): the maximum is attained at a unique point for every $q$, which is the gradient of $C$. Strict convexity cannot be dropped: for $H=[0,1]$ and $R=0$ the conjugate $C(q)=\max(0,q)$ is not differentiable. Strict convexity on $\mathrm{relint}\,H$ alone is not enough either: on $H=[-\tfrac12,\tfrac12]\times[0,1]$ the function $R(x,y)=y^2(1+x^2)$ has a positive definite Hessian on $\mathrm{relint}\,H$ but is constant ($=0$) on the bottom edge, so at $q=(0,-1)$ every point of that edge maximizes $x\cdot q-R$ over $H$ and the conjugate is not differentiable there; more generally a closed proper essentially strictly convex $R$ with effective domain between $\mathrm{relint}\,H$ and $H$ is what conjugate duality requires.
3. Suppose $R$ is strictly convex, continuous, defined on all of $H$ and differentiable, and $C(q)=\max_{x\in H}(x\cdot q-R(x))$. Then $\nabla C(q)$ is the unique maximizer. The market maker's worst-case loss, measured from the initial quantity vector $0$, is $\sup_{q\in\mathbb R^K}\bigl(\sup_{o\in O}\rho(o)\cdot q-C(q)+C(0)\bigr)$, and it equals $\sup_{x\in\rho(O)}R(x)-\min_{x\in H}R(x)$, which is finite.
4. In the same setting, the price vector after outstanding quantities $q$ equals the action of follow-the-regularized-leader on decision set $H$, with regularizer $R$, learning rate $1$ and cumulative loss vector $-q$: $\nabla C(q)=\arg\min_{w\in H}\bigl((-q)\cdot w+R(w)\bigr)$. Buying bundles corresponds to receiving negated loss vectors.
5. For a complete market on $n$ outcomes ($H$ the probability simplex $\Delta_n$), let $R$ be strictly convex and continuous on $\Delta_n$ and set $s_i(x)=R(x)-\sum_j x_j\,\partial_jR(x)+\partial_iR(x)$, with $R$ and the $s_i$ differentiable on $\mathrm{relint}\,\Delta_n$. Then $s$ is a regular strictly proper scoring rule, and the cost-function market and the market scoring rule built from $s$ are equivalent. Trades between price vectors with all coordinates positive give every trader the same profit in every outcome, every probability vector with all $s_i$ finite is reachable as a price vector, and the two markets have the same worst-case loss when started from the same initial price vector in $\mathrm{relint}\,\Delta_n$.

## Expansion

Convexity comes from (3), since non-convexity at a midpoint violates the increasing-cost inequality. A gradient outside $H$ would be separated from $\rho(O)$ by a hyperplane, giving a bundle that violates (4), and (5) yields density of the gradients in $H$. The duality form follows from conjugate duality for closed convex functions, with essential strict convexity of $R$ corresponding to differentiability of $C$; when $R$ is continuous and strictly convex on the compact set $H$, the maximizer of $x\cdot q-R(x)$ is unique and depends continuously on $q$, and Danskin's theorem gives that it is $\nabla C(q)$. Every point of $\mathrm{relint}\,H$ is such a maximizer for some $q$, because a finite convex function has a nonempty subdifferential, relative to the affine hull of $H$, at every relative interior point; this gives (5). For the loss, let $x=\nabla C(q)$ be the maximizer. Optimality gives $q\cdot\rho(o)-R(\rho(o))\le q\cdot x-R(x)$, and $C(0)=-\min_HR$, so $\rho(o)\cdot q-C(q)+C(0)\le R(\rho(o))-\min_HR$. Choosing $q$ whose prices approach $\rho(o)$ shows the bound is the supremum. The online-learning correspondence is the identity $\arg\max_{x\in H}(q\cdot x-R(x))=\arg\min_{w\in H}((-q)\cdot w+R(w))$. The complete-market equivalence uses the McCarthy–Savage–Gneiting–Raftery characterization of proper scoring rules as supergradients of convex expected-score functions, applied with expected score $R$.

Key unstated prerequisites needed before this node is ready for formalization:

- convex conjugates of closed proper convex functions, relative interiors, and the correspondence between strict convexity of $R$ and differentiability of its conjugate
- separating hyperplanes for closed convex sets
- follow-the-regularized-leader for online linear optimization
- the characterization of regular proper scoring rules by convex functions and market scoring rules

## Depends on

- [Characterization of proper scoring rules](../characterization-of-proper-scoring-rules.md)

## Proof depends on

- [Characterization of proper scoring rules](../characterization-of-proper-scoring-rules.md)

## Sources

- Jacob Abernethy, Yiling Chen and Jennifer Wortman Vaughan, "Efficient market making via convex optimization, and a connection to online learning", ACM Transactions on Economics and Computation 1(2), 2013, Article 12, pp. 1–39, [https://doi.org/10.1145/2465769.2465777](https://doi.org/10.1145/2465769.2465777) (main results).
- Jacob Abernethy, Yiling Chen and Jennifer Wortman Vaughan, "Efficient market making via convex optimization, and a connection to online learning", authors' version, [http://web.eecs.umich.edu/~jabernet/papers/ACV12.pdf](http://web.eecs.umich.edu/~jabernet/papers/ACV12.pdf) (Conditions 1–5, Theorem 3.2, Theorem 4.2, Lemma 4.3, Theorem 4.4, Section 7 with Algorithm 1 and Figure 1, Theorems 8.1 and 8.2).
