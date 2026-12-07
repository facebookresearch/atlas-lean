# Boundedness for single linkage class networks

This page concerns mass action systems whose reaction graph is connected and weakly reversible, with rate constants that may change in time but stay between two fixed positive bounds. It asks whether every trajectory that starts in the positive orthant stays bounded as time goes to infinity.

**Setting.** A mass action system $\{\mathscr{S},\mathscr{C},\mathscr{R},\mathscr{K}(t)\}$ with species $S_1,\dots,S_N$ has a finite set $\mathscr{C}$ of complexes $y\in\mathbb{Z}^N_{\ge0}$, a finite set $\mathscr{R}$ of reactions $y\to y'$ between complexes, and rate functions $\kappa_{y\to y'}(t)>0$. Here $\mathbb{R}^N_{>0}$ is the set of vectors in $\mathbb{R}^N$ with all coordinates positive. For $x\in\mathbb{R}^N_{>0}$ and a complex $y$, we write $x^{y}=x_1^{y_1}\cdots x_N^{y_N}$. The trajectory $\phi(t)=\phi(t,x_0)$ with initial point $x_0$ evolves by

$$\dot\phi(t)=\sum_{y\to y'\in\mathscr{R}}\kappa_{y\to y'}(t)\,\phi(t)^{y}\,(y'-y),\qquad \phi(0)=x_0\in\mathbb{R}^N_{>0}.$$

The *reaction graph* has the complexes as nodes and a directed edge from $y$ to $y'$ for each reaction $y\to y'\in\mathscr{R}$. The system is *weakly reversible* if every reaction lies on a directed cycle of the reaction graph. It has a *single linkage class* if the reaction graph is connected. It has *bounded kinetics* if there is $\eta>0$ with $\eta<\kappa_{y\to y'}(t)<1/\eta$ for all reactions and all $t$ (the non-autonomous case includes constant rates). For $x\in\mathbb{R}^N$, $|x|$ is its Euclidean norm. For a real function $f$ of $t\ge0$, its limit superior is $\limsup_{t\to\infty}f(t)=\lim_{T\to\infty}\sup_{t\ge T}f(t)$. This is the largest limit of $f(t_n)$ along sequences of times $t_n\to\infty$, and it may be $+\infty$.

**Theorem.** For a single-linkage-class, weakly reversible, non-autonomous mass action system with bounded kinetics, $\limsup_{t\to\infty}|\phi(t,x_0)|<\infty$ for every $x_0\in\mathbb{R}^N_{>0}$.

## Depends on

- [Weak reversibility is equivalent to strongly connected linkage classes](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-weakly-reversible-iff-reachable.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Tier lemma for partially monotonic sequences](tier-lemma-for-partially-monotonic-sequences.md)
- [Weak reversibility is equivalent to strongly connected linkage classes](../../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-weakly-reversible-iff-reachable.md)

## Expansion

Suppose a trajectory were unbounded. Extract times along which $|\phi|\to\infty$ and a partially monotonic subsequence, and sort complexes into tiers by the size of their monomials. Along such a sequence the dominant term of $\dot\phi$ comes from reactions whose source lies in the top tier. The quantity that decreases is the Lyapunov function $V_1(x)=\sum_i\big(x_i(\ln x_i-1)+1\big)$, with $\nabla V_1=\ln x$. The dominant terms of $\sum\kappa_{y\to y'}\phi^y(y'-y)\cdot\ln\phi$ come from reactions leaving the top tier and are strictly negative, unless the top tier is a union of linkage classes. With a single linkage class that would make the top tier all complexes. Then the $w$ of the [Tier lemma for partially monotonic sequences](tier-lemma-for-partially-monotonic-sequences.md) satisfies $w\cdot(y'-y)=0$ for every reaction, so $w\cdot x_n$ is constant on the compatibility class. But $w\cdot x_n\to-\infty$ if $V\ne\varnothing$, and $w\cdot x_n\to0$ with $w\ge0$, $w\ne0$ if $V=\varnothing$, a contradiction. Hence $V_1$ decreases whenever $\phi$ is far out, which contradicts unboundedness. Bounded kinetics keeps the rate constants from changing tier orderings.

## Sources

- David F. Anderson, "Boundedness of trajectories for weakly reversible, single linkage class reaction systems", Journal of Mathematical Chemistry 49 (2011), 2275–2290, <https://doi.org/10.1007/s10910-011-9886-4>; numbering as in arXiv:1104.4992: Theorem 3.12.
