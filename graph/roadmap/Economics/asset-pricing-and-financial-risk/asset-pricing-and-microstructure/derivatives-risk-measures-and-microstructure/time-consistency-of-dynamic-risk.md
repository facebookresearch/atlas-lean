# Time consistency of dynamic monetary risk measures

A dynamic monetary risk measure in discrete time is time consistent exactly when it is recursive, each period's risk being the risk of the next period's risk; in the convex case this corresponds to a cocycle condition on penalties.

**Setting.** Let $t=0,1,\dots,T$ with filtration $(\mathcal{F}_t)$ on $(\Omega,\mathcal{F}_T,\mathbb{P})$ and $L^\infty_t=L^\infty(\mathcal{F}_t)$. A dynamic monetary risk measure is a family $\rho_t:L^\infty_T\to L^\infty_t$ that is monotone, normalized ($\rho_t(0)=0$) and conditionally cash invariant: $\rho_t(X+m)=\rho_t(X)-m$ for $m\in L^\infty_t$; set $\rho_T(X)=-X$. It is time consistent if for all $t<T$ and $X,Y\in L^\infty_T$,

$$
\rho_{t+1}(X)\le\rho_{t+1}(Y)\ \text{a.s.}\quad\Longrightarrow\quad\rho_t(X)\le\rho_t(Y)\ \text{a.s.}
$$

**Theorem (Cheridito, Delbaen and Kupper 2006, terminal positions).** The family is time consistent if and only if it is recursive:

$$
\rho_t(X)=\rho_t\big(-\rho_{t+1}(X)\big)\qquad\text{for all }t<T,\ X\in L^\infty_T .
$$

If each $\rho_t$ is conditionally convex and continuous from above, with representations over measures equivalent to $\mathbb{P}$ under the relevance conditions of the cited work, time consistency is equivalent to the cocycle identity $\alpha_t(\mathbb{Q})=\alpha_{t,t+1}(\mathbb{Q})+\mathbb{E}_{\mathbb{Q}}[\alpha_{t+1}(\mathbb{Q})\mid\mathcal{F}_t]$ for the minimal penalties. The cited paper proves these for bounded adapted processes, which contain terminal positions as a special case.

## Expansion

- Since $\rho_{t+1}(X)$ is $\mathcal{F}_{t+1}$-measurable, cash invariance gives $\rho_{t+1}(-\rho_{t+1}(X))=\rho_{t+1}(X)$; time consistency applied in both directions yields recursion.
- Conversely, recursion and monotonicity of $\rho_t$ give time consistency.
- In the convex case, compute the penalty of the composition $\rho_t\circ(-\rho_{t+1})$ and identify it with the sum of one-step and conditional future penalties.

## Depends on

None.

## Proof depends on

None.

## Sources

- [P. Cheridito, F. Delbaen and M. Kupper, Dynamic monetary risk measures for bounded discrete-time processes, Electronic Journal of Probability 11 (2006), 57-106](https://doi.org/10.1214/ejp.v11-302)
