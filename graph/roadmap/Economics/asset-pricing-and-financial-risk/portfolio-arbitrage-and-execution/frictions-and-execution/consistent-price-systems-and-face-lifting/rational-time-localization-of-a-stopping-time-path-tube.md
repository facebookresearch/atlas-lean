# Rational-time localization of a stopping-time path tube

**Lemma (Guasoni, Rásonyi and Schachermayer, Appendix proof of Lemma 2.9, p. 515).** Fix $T>0$ and an integer $d\ge 1$, and write $\mathbb R^d_{++}=(0,\infty)^d$. On a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{t\in[0,T]},\mathbb P)$, let $S=(S_t)_{t\in[0,T]}$ be an adapted $\mathbb R^d_{++}$-valued process with continuous sample paths for every $\omega\in\Omega$. Let $\tau$ be an $[0,T]$-valued stopping time and $A\in\mathcal F_\tau$ an event contained in $\{\tau<T\}$. Let $f$ be an $\mathcal F_\tau$-measurable random element of the space of continuous paths from $[0,T]$ to $\mathbb R^d_{++}$ starting at $(1,\ldots,1)$, with the uniform topology. Write $f_\omega=f(\omega)$ and $f^i$ for its $i$th coordinate as a random path. Let $\eta$ be an $\mathcal F_\tau$-measurable positive real random variable and put $K=\max_{1\le i\le d}\lVert f^i\rVert_\infty\lVert 1/f^i\rVert_\infty$, where $\lVert h\rVert_\infty=\sup_{0\le u\le T}|h(u)|$ for a scalar path $h$. Write $\odot$ for coordinatewise multiplication and $\lVert\cdot\rVert$ for the Euclidean norm. For $q\in\mathbb Q\cap[0,T)$, define

$$
A_q=\left\{\omega\in A:\tau(\omega)\le q,\quad \sup_{\tau(\omega)\le s\le q}\lVert S_s(\omega)-f_\omega(s-\tau(\omega))\odot S_{\tau(\omega)}(\omega)\rVert\le\frac{\eta(\omega)}{2K(\omega)}\right\}.
$$

Then $A_q\in\mathcal F_q$ and $A=\bigcup_{q\in\mathbb Q\cap[0,T)}A_q$. In particular, if $\mathbb P(A)>0$, then $\mathbb P(A_q)>0$ for some such $q$.

## Depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof

On $\{\tau\le q\}$, membership in $A$ and the values of $\tau$, $S_\tau$, $f$, and $\eta$ are measurable with respect to $\mathcal F_q$. In particular, $S_\tau$ on this event is the limit of evaluations at finite-grid approximations to $\tau\wedge q$ with grid points in $[0,q]$. To check the supremum bound it suffices to check every rational $r\in[0,q]$ for which $\tau\le r$: these times are dense in $[\tau,q]$ when $\tau<q$, and they include $q$ when $\tau=q$. Each check is $\mathcal F_q$-measurable, so $A_q\in\mathcal F_q$.

For each $\omega\in A$, the center agrees with the observed path at $s=\tau(\omega)$ because every coordinate of $f_\omega(0)$ is one. By continuity their distance remains less than the positive tolerance $\eta(\omega)/(2K(\omega))$ on some interval to the right of $\tau(\omega)$. A rational $q$ strictly between $\tau(\omega)$ and $T$ can be chosen in that interval. Thus the $A_q$ cover $A$, and countability gives the positive-probability conclusion.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Appendix, proof of Lemma 2.9, p. 515, definition and countable covering by the events $A_q$; the tube center and the ratio bound are written here coordinatewise.
