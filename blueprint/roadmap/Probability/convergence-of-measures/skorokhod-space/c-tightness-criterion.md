# C-tightness: tight laws with vanishing maximal jumps have continuous limit points

Let $(E,r)$ be a metric space, $T>0$, and $D=D([0,T],E)$ the [Skorokhod space](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md) with the J1 metric. A path $x\in D$ is right-continuous on $[0,T)$ and has a left limit $x(t-)$ in $E$ at each $t\in(0,T]$. Write

$$j_x(t)=r(x(t),x(t-)),\qquad J(x)=\sup_{0<t\le T}j_x(t).$$

Let $\mu_n$ be the Borel laws of $D$-valued random elements $X^n$. If the laws are tight and $J(X^n)\to0$ in probability, then every weak subsequential limit $\mu$ of the laws satisfies $\mu(C([0,T],E))=1$. A sequence of laws is called **C-tight** if it is tight and every weak subsequential limit has this property.

## Proof

**Comparing jumps under a time change.** Every càdlàg path on $[0,T]$ has bounded range. Indeed, just to the left of each $t>0$ its values lie within distance $1$ of $x(t-)$, and on a sufficiently short interval starting at each $t<T$ they lie within distance $1$ of $x(t)$. At $0$ only the right interval is needed; at $T$ include the single value $x(T)$ along with the left interval. This gives each time a relative neighborhood with bounded image. Finitely many cover $[0,T]$ by compactness, so their images have bounded union. All the left limits belong to the closure of that union, which is still bounded. Thus $J(x)<\infty$; neither completeness nor a vector space structure is needed.

Fix $x,y\in D$. For any increasing homeomorphism $\lambda:[0,T]\to[0,T]$, set

$$e_\lambda=\sup_{s\in[0,T]}r(x(s),y(\lambda(s))).$$

The map $\lambda$ fixes $0$ and $T$. At time $t$ the value of $y\circ\lambda$ is $y(\lambda(t))$; for $t<T$ this is also its right limit, since $s\downarrow t$ gives $\lambda(s)\downarrow\lambda(t)$. For $0<t\le T$, strict increase and continuity give $\lambda(s)\uparrow\lambda(t)$ from below as $s\uparrow t$, so $(y\circ\lambda)(t-)=y(\lambda(t)-)$. Taking this left limit in $r(x(s),y(\lambda(s)))\le e_\lambda$ gives $r(x(t-),y(\lambda(t)-))\le e_\lambda$. The triangle inequality at the two ends of the jump now gives

$$|j_x(t)-j_y(\lambda(t))|
\le r(x(t),y(\lambda(t)))+r(x(t-),y(\lambda(t)-))\le 2e_\lambda.$$

Since $\lambda$ maps $(0,T]$ onto $(0,T]$, the supremum of $j_y(\lambda(t))$ over those $t$ is $J(y)$. Taking suprema in both directions yields $|J(x)-J(y)|\le 2e_\lambda$. The J1 metric used here is

$$d(x,y)=\inf_\lambda\max\left\{\sup_{s\in[0,T]}|\lambda(s)-s|,\ e_\lambda\right\}.$$

The maximum dominates $e_\lambda$ for every $\lambda$. Taking the infimum therefore proves $|J(x)-J(y)|\le 2d(x,y)$. In particular $J$ is continuous and Borel measurable.

**Which paths have no jump?** Since $j_x(t)\ge0$, $J(x)=0$ exactly when $x(t-)=x(t)$ for every $0<t\le T$. Together with right continuity this is precisely continuity on $[0,T]$: left continuity is required at $T$, but there is no jump to test at $0$. Hence $C([0,T],E)=J^{-1}(\{0\})$ is closed. For example, in $E=\mathbb R$ the unit step $h=\mathbf 1_{[T/2,T]}$ has $J(h)=1$. Every continuous ramp $g$, however steep, has $J(g)=0$ and therefore $d(g,h)\ge 1/2$. Narrowing a ramp cannot produce a J1 limit with that jump.

**Passing to the laws.** Fix any subsequence for which $\mu_{n_k}\Rightarrow\mu$. For $\eta>0$, $G_\eta=\{x:J(x)>\eta\}$ is open. The open-set Portmanteau inequality gives

$$\mu(G_\eta)\le\liminf_{k\to\infty}\mu_{n_k}(G_\eta)
=\liminf_{k\to\infty}\mathbb P(J(X^{n_k})>\eta)=0,$$

where the last equality is the convergence in probability hypothesis. To see the direction of the inequality directly, the bounded continuous functions $f_m(x)=\min\{1,m\max\{J(x)-\eta,0\}\}$ increase to $\mathbf 1_{G_\eta}$. For each $m$, weak convergence gives $\int f_m\,d\mu=\lim_k\int f_m\,d\mu_{n_k}\le\liminf_k\mu_{n_k}(G_\eta)$. Monotone convergence gives the claimed bound on letting $m\to\infty$. Now $\{J>0\}=\bigcup_{m\ge1}G_{1/m}$ has $\mu$-measure zero, so $\mu(C([0,T],E))=1$. This argument identifies a property of any limit that exists, not a particular limit law. Tightness is the separate hypothesis that completes C-tightness; the argument does not assert existence of a weakly convergent subsequence.

## Examples separating the hypotheses

- In $E=\mathbb R$, let $z(t)=0$ for $t<T$ and $z(T)=1$. The constant sequence of laws $\delta_z$ is tight (the singleton $\{z\}$ is compact) and converges weakly to $\delta_z$. Its only jump is at $T$, so $J(z)=1$ and the limit gives continuous paths mass zero.
- Conversely, let $x_n(t)=n$ for all $t\in[0,T]$. These continuous real paths have $J(x_n)=0$, but $d(x_n,x_m)=|n-m|$: the spatial error is $|n-m|$ for every time change, and the identity attains it. No compact set can contain all these paths, since they are pairwise at distance at least $1$. Tightness of the laws $\delta_{x_n}$ would require one compact set of mass at least $1/2$ for every $n$, hence one containing them all.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Tight family of probability measures](../tightness-of-probability-measures/is-tight-family.md)
- [Convergence in measure in the textbook ε-formulation](../convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Monotone convergence theorem with suprema](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

For each cited edition, identify a theorem or page range for the continuous-limit criterion and compare its state space, time interval and treatment of the terminal jump with the statement above. Record which conclusions the passage supports separately from the factor $2$ proved here for the displayed metric.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Chapter 3, Section 13.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, Chapter 3, Section 10.
