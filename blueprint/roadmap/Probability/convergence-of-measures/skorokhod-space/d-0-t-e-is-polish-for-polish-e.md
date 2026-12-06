# D([0,T],E) is Polish for Polish E

Let $(E,r)$ be a complete separable metric space and $0<T<\infty$. The [Skorokhod space](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md) $D=D([0,T],E)$ consists of paths right-continuous on $[0,T)$ with left limits in $E$ on $(0,T]$. Its $J_1$ topology has a **complete metric** $d^\circ$, and $D$ is separable in this metric. In particular, $D$ is Polish.

Let $\Lambda_T$ be the increasing homeomorphisms of $[0,T]$ onto itself. Every such clock fixes $0$ and $T$. Put $\Delta(\lambda)=\sup_t|\lambda(t)-t|$ and $R(x,y;\lambda)=\sup_t r(x(t),y(\lambda(t)))$, including $T$ in both suprema. The two metrics differ only in how they charge the clock:

$$
L(\lambda)=\|\lambda\|^\circ=\sup_{0\le s<t\le T}\left|\log\frac{\lambda(t)-\lambda(s)}{t-s}\right|,\qquad
d^\circ(x,y)=\inf_{\lambda\in\Lambda_T}\max\{L(\lambda),R(x,y;\lambda)\}.
$$

The original $J_1$ metric $d$ uses $\Delta(\lambda)$ in place of $L(\lambda)$. The log-cost can be infinite for an individual clock; the infimum defining $d^\circ$ is finite.

## A finite partition for a càdlàg path

For any $x\in D$ and $\eta>0$ there is a partition $0=a_0<\cdots<a_p=T$ such that the image of each $[a_i,a_{i+1})$ has diameter less than $\eta$. The point $T$ is a separate cell: there is no requirement that $x(T)$ be close to $x(T-)$.

Indeed, call $b$ reachable if $[0,b)$ has such a finite partition, counting the empty partition at $0$. Let $a$ be the supremum of the reachable points. If $a>0$, the left limit at $a$ puts all values on some $[a-\delta,a)$ within $\eta/3$ of $x(a-)$. If $a$ is not already reachable, append $[b,a)$ to a partition reaching some $b$ in that interval. Thus $a$ is reachable in either case. If $a<T$, right-continuity gives a further half-open cell starting at $a$ of diameter less than $\eta$, contradicting maximality. This proves the assertion. In particular the image of each path is bounded: it is a finite union of bounded sets, including the terminal singleton.

## Clocks and the metric axioms

For $c\ge0$ finite, $L(\lambda)\le c$ means precisely that every secant slope lies in $[e^{-c},e^c]$. Swapping a pair of times for its image reciprocates the slope of the inverse, so $L(\lambda^{-1})=L(\lambda)$. A slope of $\mu\circ\lambda$ is the product of a slope of $\lambda$ and a slope of $\mu$ on the image interval. Hence $L(\mu\circ\lambda)\le L(\mu)+L(\lambda)$. Taking the secant from $0$ gives

$$
\Delta(\lambda)\le T(e^{L(\lambda)}-1) \quad\text{if }L(\lambda)<\infty,\qquad \Delta(\lambda^{-1})=\Delta(\lambda),
$$

the last equality by substituting $u=\lambda(t)$.

The identity clock has zero cost on the diagonal and gives a finite bound for any pair, since both paths have bounded images. All costs are nonnegative. The substitution $u=\lambda(t)$ gives $R(y,x;\lambda^{-1})=R(x,y;\lambda)$, proving symmetry. For clocks from $x$ to $y$ and from $y$ to $z$, respectively,

$$
R(x,z;\mu\circ\lambda)\le R(x,y;\lambda)+R(y,z;\mu).
$$

Together with the composition bound for $L$, this bounds the cost of the composite by the sum of the two costs. Taking clocks arbitrarily close to the two infima gives the triangle inequality.

If $d^\circ(x,y)=0$, choose clocks $\lambda_n$ with both costs tending to zero. Then $\Delta(\lambda_n)\to0$. At $T$ the spatial bound gives $x(T)=y(T)$ directly. For $t<T$ and $\eta>0$ take $h>0$ so small that on $[t,t+h)\subset[0,T)$ both paths stay within $\eta$ of their respective values at $t$. Set $s=t+h/2$. For large $n$, $\lambda_n(s)$ belongs to the same interval. Comparing $x(t),x(s),y(\lambda_n(s)),y(t)$ gives $r(x(t),y(t))\le 2\eta+R(x,y;\lambda_n)$. Let $n\to\infty$ and then $\eta\downarrow0$. Thus the metric separates paths, even at jumps.

## The same topology, not the same control on clocks

The displacement estimate gives $d^\circ(x_n,x)\to0\Rightarrow d(x_n,x)\to0$. Its converse is not a clock estimate: for $0<2h<T$, interpolate linearly through $(0,0),(h,h/2),(2h,2h),(T,T)$. This clock has displacement $h/2$ but log-cost $\log 2$, however small $h$ is.

Suppose $d(x_n,x)\to0$. Choose clocks $\theta_n$ from the time of $x_n$ to that of $x$ with $\Delta(\theta_n)\to0$ and $e_n=R(x_n,x;\theta_n)\to0$. Fix $\eta>0$ and take a small-oscillation partition $(a_i)$ of the **limit path** $x$ as above. In the time of $x_n$ the matching knots are $b_{n,i}=\theta_n^{-1}(a_i)$. Since $\Delta(\theta_n^{-1})\to0$, $b_{n,i}\to a_i$. Let $\gamma_n$ go in the opposite direction, from limit time to $x_n$ time, by linear interpolation of $a_i\mapsto b_{n,i}$. Its finitely many slopes

$$
\frac{b_{n,i+1}-b_{n,i}}{a_{i+1}-a_i}
$$

tend to $1$ on this **fixed** partition. Every secant is a weighted average of these slopes, so $L(\gamma_n)=L(\gamma_n^{-1})\to0$. For $u\in[a_i,a_{i+1})$, both $u$ and $\theta_n(\gamma_n(u))$ lie in that same half-open cell, even at its left endpoint. Hence

$$
r(x_n(\gamma_n(u)),x(u))\le e_n+r(x(\theta_n(\gamma_n(u))),x(u))\le e_n+\eta.
$$

At $T$ both clocks fix $T$, giving the sharper bound $e_n$. Substituting $t=\gamma_n(u)$ shows that the **forward** clock $\gamma_n^{-1}$ has $R(x_n,x;\gamma_n^{-1})\le e_n+\eta$. Thus $\limsup_n d^\circ(x_n,x)\le\eta$ for every $\eta>0$. The two metrics have the same convergent sequences and therefore the same topology.

## Completeness: align first, then undo the limiting clock

From a $d^\circ$-Cauchy sequence take a subsequence $(u_k)_{k\ge1}$ with $d^\circ(u_k,u_{k+1})<2^{-k-1}$. Choose $\lambda_k$ from the time of $u_k$ to that of $u_{k+1}$ with $L(\lambda_k),R(u_k,u_{k+1};\lambda_k)<2^{-k}$. Write $S_k=\sum_{j=k}^\infty 2^{-j}$. Starting at $A_1=\mathrm{id}$, put $A_{k+1}=\lambda_k\circ A_k$. Each $A_k$ takes the same reference time into the time of $u_k$. For $m>k$,

$$
A_m\circ A_k^{-1}=\lambda_{m-1}\circ\cdots\circ\lambda_k,\qquad L(A_m\circ A_k^{-1})\le\sum_{j=k}^{m-1}2^{-j}\le S_k.
$$

Consequently $\sup_s|A_m(s)-A_k(s)|\le T(e^{S_k}-1)$, so the $A_k$ converge uniformly to a continuous $A$. Their secant slopes all lie in $[e^{-S_1},e^{S_1}]$. The inequalities pass to $A$, which is strictly increasing with Lipschitz inverse on its image; since it fixes $0,T$ it maps onto $[0,T]$. More is true than uniform convergence: for fixed $k$, pass $m\to\infty$ in the two secant inequalities for $A_m\circ A_k^{-1}$ at each $s<t$. This gives $L(A\circ A_k^{-1})\le S_k$, a bound tending to zero for the **relative** clock.

The aligned paths $v_k=u_k\circ A_k$ are càdlàg, since increasing homeomorphisms preserve right approaches and left approaches. Their successive uniform spatial distances are less than $2^{-k}$ by the choice of $\lambda_k$. They are uniformly Cauchy; completeness of $E$ gives a pointwise limit $v$, and the tail estimate gives $\sup_s r(v_k(s),v(s))\le S_k$. Uniform approximation by $v_k$ preserves right-continuity. For $t>0$, passing to the left limit in $r(v_k(s),v_m(s))\le\sup_w r(v_k(w),v_m(w))$ shows that $(v_k(t-))_k$ is Cauchy. Let its limit be $\ell\in E$. To see $v(s)\to\ell$ as $s\uparrow t$, first choose $k$ making the uniform error and $r(v_k(t-),\ell)$ small, then take $s<t$ sufficiently near $t$ that $r(v_k(s),v_k(t-))$ is small. This works at $T$ without identifying $v(T)$ with its left limit.

Set $x=v\circ A^{-1}\in D$. The clock $A\circ A_k^{-1}$ now runs from $u_k$ time to $x$ time: at $t=A_k(s)$ it pairs $u_k(A_k(s))=v_k(s)$ with $x(A(s))=v(s)$. Its spatial error and log-cost are both at most $S_k$. Thus $d^\circ(u_k,x)\to0$, and by the Cauchy property and the triangle inequality the entire original sequence converges to $x$.

## Separability and the real-valued corollary

Fix a countable dense subset $Q$ of $E$. Take all step paths with finite ordered lists of interior knots in $\mathbb Q\cap(0,T)$, a value in $Q$ for each half-open cell, and an independently chosen value in $Q$ at $T$. Finite lists from countable sets form a countable set. The fixed endpoints are not in the list of rational knots, so $T$ need not be rational.

Given $x$ and $\eta>0$, use its partition $(a_i)$ above. Choose ordered rational $q_i$ arbitrarily close to the interior $a_i$ and set $q_0=0$, $q_p=T$. The clock $\lambda$ interpolating $a_i\mapsto q_i$ has $L(\lambda)<\eta$ if the approximations are close enough: the finitely many positive cell lengths are fixed and each slope tends to $1$. On $[q_i,q_{i+1})$ give the step path $y$ a value within $\eta$ of $x(a_i)$, and choose $y(T)$ within $\eta$ of $x(T)$. Then $R(x,y;\lambda)\le2\eta$, proving density in $d^\circ$. The separate terminal value matters: the real path zero on $[0,T)$ and one at $T$ cannot be approximated with spatial error below $1/2$ by a step path that takes its last cell value at $T$, under any clock.

For $E=\mathbb R$ with its usual metric, rational heights suffice. Real càdlàg paths thus form a separable, completely metrizable $J_1$ space: it is $d^\circ$ that the completeness proof concerns, not every metric inducing $J_1$.

## Tight laws and weak compactness

Let $\mathcal F$ be a family of Borel probability measures on $D$, with weak convergence tested against bounded continuous real functions. Then $\mathcal F$ is tight (one compact set carries mass at least $1-\varepsilon$ for every law, for each $\varepsilon>0$) if and only if its weak closure is compact. Tightness implies compactness of the closure by the [tight-to-compact direction of Prokhorov's theorem](../prokhorov-theorem-on-a-polish-space.md), since $D$ is metric and hence Hausdorff. The [sequential real-line theorem](../prokhorov-theorem/prokhorov-sequential.md) concerns laws on $\mathbb R$, not laws on a path space, even when the paths are real-valued.

For the converse let $C=\overline{\mathcal F}$ be weakly compact; the empty family is immediate. Fix $0<\varepsilon<1$. For each $k\ge1$ the open $d^\circ$-balls of radius $2^{-k}$ about a countable dense set cover $D$. Let $U_{k,m}$ be increasing finite unions of these balls exhausting $D$. Each law in $C$ gives some $U_{k,m}$ mass greater than $1-\varepsilon 2^{-k}$. For open $U$ the map $\mu\mapsto\mu(U)$ is lower semicontinuous: if $U\ne D$, the bounded continuous functions $\min(1,j\,d^\circ(\cdot,D\setminus U))$ increase to its indicator (here the distance is to the closed complement); for $U=D$ use the constant one. Thus the sets of laws satisfying the strict mass bound form an increasing open cover of $C$ in its relative topology. A finite subcover gives a single $m_k$ for all its laws.

Replace the finitely many open balls in $U_{k,m_k}$ by closed balls of the same radius, with union $F_k$. Then $K=\bigcap_{k\ge1}F_k$ is closed and totally bounded: at each scale it is covered by finitely many balls of radius $2^{-k}$. It is compact since $d^\circ$ is complete. For every $\mu\in C$, countable subadditivity gives $\mu(D\setminus K)\le\sum_{k\ge1}\varepsilon 2^{-k}=\varepsilon$. In particular the same $K$ works for the original family.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Tight family of probability measures](../tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../prokhorov-theorem-on-a-polish-space.md)

## Expansion

Identify the original-edition locators for the complete metric and the separability argument, distinguishing the time interval and state space at each locator. On a fixed interval, rescaling time from $[0,1]$ to $[0,T]$ leaves the secant ratios unchanged; a half-line Polishness statement alone does not identify the metric with fixed terminal time used here.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Chapter 3 (background on the Skorokhod topology).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Chapter 3, Section 5 (the half-line space $D_E[0,\infty)$).
