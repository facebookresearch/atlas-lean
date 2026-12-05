# Hitting times of closed sets by continuous adapted processes are stopping times

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0})$ be a filtered measurable space. Give the metric space $(E,d)$ its Borel $\sigma$-algebra. Suppose each $X_t:\Omega\to E$ is $\mathcal F_t$-measurable and the path $s\mapsto X_s(\omega)$ is continuous for **every** $\omega$. For a closed set $C\subseteq E$, define

$$\tau_C(\omega)=\inf\{s\ge0:X_s(\omega)\in C\},\qquad \inf\varnothing=+\infty.$$

Then $\tau_C$ is a stopping time: $\{\tau_C\le t\}\in\mathcal F_t$ for every finite $t\ge0$. Neither completeness nor right-continuity of the filtration is required.

## Proof

If $C=\varnothing$, no path hits it and $\{\tau_C\le t\}=\varnothing$. This case must be separated from the distance test: the real-valued distance to the empty set is taken to be zero, whereas the infimum of an empty set of **hitting times** is $+\infty$.

Suppose $C\ne\varnothing$. Write $g(x)=\inf_{c\in C}d(x,c)$. This is a finite nonnegative, $1$-Lipschitz function on $E$, and its zero set is $\overline C=C$. Fix $t\ge0$ and put $D_t=(\mathbb Q\cap[0,t])\cup\{t\}$. This deterministic countable set is dense in $[0,t]$; it includes the endpoint even when $t$ is irrational.

Fix a path. Its set of hit times is closed in $[0,\infty)$, being the preimage of $C$. If its infimum is finite, there are hit times arbitrarily close to that infimum, so closedness makes the infimum itself a hit. Thus $\tau_C\le t$ means precisely that a hit occurs in $[0,t]$, including at $t$.

The continuous real function $s\mapsto g(X_s(\omega))$ on the nonempty compact interval $[0,t]$ attains a minimum: its image is compact in $\mathbb R$, hence closed and bounded and contains its infimum. At a minimizer, continuity along a sequence in $D_t$ approaching it shows that the infimum on $D_t$ is at most that minimum; the reverse inequality follows from $D_t\subseteq[0,t]$. Consequently

$$m_t(\omega):=\inf_{s\in D_t}g(X_s(\omega))=\min_{0\le s\le t}g(X_s(\omega)),\qquad \{\tau_C\le t\}=\{m_t=0\}.$$

Indeed, a hit makes the minimum zero, and a zero minimum gives an actual hit at a minimizer, not necessarily at a grid time. When $t=0$, $D_0=\{0\}$ and the event is exactly $\{X_0\in C\}$.

Continuity makes $g$ Borel measurable on $E$. For each $s\in D_t$, $g\circ X_s$ is therefore $\mathcal F_s$-measurable, hence $\mathcal F_t$-measurable. Their countable infimum $m_t$ is a measurable real function: for any $a\in\mathbb R$, $\{m_t<a\}=\bigcup_{s\in D_t}\{g(X_s)<a\}$. In particular the hit event is the observable event

$$\{m_t=0\}=\bigcap_{n=1}^{\infty}\ \bigcup_{s\in D_t}\{g(X_s)<1/n\}\in\mathcal F_t.$$

The equality with the hit event holds path by path. With only almost-sure continuity it would hold off an exceptional null set; this alone does not put the event itself in an uncompleted $\mathcal F_t$.

## Interval and simplex examples

For a continuous adapted $[0,1]$-valued process, the first visit to $\{0,1\}$ (the absorption time when the endpoints are absorbing) is a hit of a closed set. For $0<a<1/2$, the first exit from $(a,1-a)$ is the first hit of its relative complement $[0,a]\cup[1-a,1]$, also closed. Either time is zero if the process starts in its target.

In the standard simplex with its relative Euclidean metric, a nonempty face is closed: it is given by setting some coordinates equal to zero. For such a face $F$ and $r\ge0$, its closed $r$-neighborhood $\{x:d(x,F)\le r\}$ is closed by continuity of the distance. Thus first hits of faces and of their closed neighborhoods are stopping times as well.

## Why an open target is different

For an open $O$, the infimum $\tau_O$ is strictly less than $t$ exactly when some visit occurs before $t$. Right-continuity of the path keeps it in $O$ for a short interval to the right of that visit, so there is a rational visit time still less than $t$. Hence $\{\tau_O<t\}=\bigcup_{q\in\mathbb Q\cap[0,t)}\{X_q\in O\}\in\mathcal F_t$. This gives a **strict** inequality; the infimum of the visit times need not be a visit. If the filtration is right-continuous, then $\{\tau_O\le t\}=\bigcap_{n\ge1}\{\tau_O<t+1/n\}$ belongs to $\mathcal F_t$: for each $u>t$, the same intersection can be taken over a tail with $t+1/n<u$, so it belongs to every $\mathcal F_u$ and hence to $\mathcal F_t$. See [hitting times of open sets](usual-conditions-and-continuous-time-hitting-tim.md).

For failure without that hypothesis, let $\Omega=\{0,1\}$, $A=\{1\}$, and take $\mathcal F_s$ trivial for $s\le1$ and the full power set for $s>1$. The real process $X_s=(s-1)_+\mathbf 1_A$ has continuous paths and is adapted: it is identically zero through time $1$. Its visit times to $(0,\infty)$ form $(1,\infty)$ on $A$ and the empty set otherwise. Thus $\tau=1$ on $A$ and $+\infty$ elsewhere, but $\{\tau\le1\}=A\notin\mathcal F_1$.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md)
- [The distance to a nonempty set vanishes exactly on its closure](../../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md)
- [Heine–Borel for real closed bounded sets](../../../../Topology/metric-spaces/heine-borel.md)
- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Countable infima of measurable real functions are measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-inf.md)

## Expansion

Pinpoint the closed-set and open-set hitting-time results in the cited edition. In particular, distinguish the state space and the path and filtration hypotheses of those results from the metric-space, every-path argument above.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://doi.org/10.1007/978-1-4612-0949-2>, Ch. 1 (stopping times and hitting times).
