# Linear growth of the permanence polygon level

**Lemma (Craciun, Nazarov and Pantea, §6.2, proof of Theorem 6.4).** Let $\Phi:D\to[a,b]$ be a permanence polygon level. Let $T>0$, let $U$ be an open subset of $\mathbb R^2_{>0}$ contained in $D$, and let $c:[0,T]\to U$ be a $C^1$ curve. Write $\dot c(s)=c'(s)$, with one-sided derivatives at the endpoints. Assume $\Phi$ is continuous on $U$. For each $p\in c([0,T])$, assume there is an open neighborhood $V_p\subseteq U$ of $p$ and two $C^1$ functions $\Phi_{p,1},\Phi_{p,2}:V_p\to\mathbb R$ such that both agree with $\Phi$ at $p$ and

$$
\Phi(q)\in\{\Phi_{p,1}(q),\Phi_{p,2}(q)\}\qquad(q\in V_p).
$$

Where $\Phi$ is $C^1$ on a neighborhood of $p$, the two branches may both be taken equal to $\Phi$. If there is a constant $\zeta>0$ such that

$$
\nabla\Phi_{c(s),i}(c(s))\cdot\dot c(s)>\zeta
\qquad(0\le s\le T,\ i=1,2),
$$

then

$$
\Phi(c(T))-\Phi(c(0))>\zeta T.
$$

The subgradient chain rule and the generalized mean-value step in the source give a scalar comparison: at some $\tau\in[0,T]$, writing $p=c(\tau)$, the secant slope satisfies

$$
\frac{\Phi(c(T))-\Phi(c(0))}{T}
\in \operatorname{conv}\{\nabla\Phi_{p,1}(p)\cdot\dot c(\tau),\ \nabla\Phi_{p,2}(p)\cdot\dot c(\tau)\}.
$$

The convex hull here is the interval between the two branch derivatives. Both ends exceed $\zeta$, so the secant slope does too.

## Depends on

- [Permanence polygon level](permanence-polygon-level.md)

## Sources

- G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329, §6.2, proof of Theorem 6.4, equations (6.7)–(6.9) and the concluding growth inequality. <https://arxiv.org/abs/1010.3050>
