# Martingale-problem limits on a locally compact state space

Let $E$ be a locally compact Polish space, $T>0$, and $\mu$ a probability law on $E$. Equip the path space $D=D([0,T],E)$ with the Skorokhod $J_1$ topology. Let $\mathcal G$ be a countable set of pairs $(f,Af)$ with $f\in C_c(E)$ and $Af\in C_b(E)$, where the functions are real-valued. Suppose every pair $(h,g)$ in the graph of $A$ is a bounded-pointwise limit of a sequence $(f_m,Af_m)$ in $\mathcal G$: both components converge pointwise on $E$ and

$$
\sup_m\bigl(\|f_m\|_\infty+\|Af_m\|_\infty\bigr)<\infty.
$$

For each $N$, let $X^N$ be a càdlàg $E$-valued process. Assume:

1. For each $(f,Af)\in\mathcal G$, the process $f(X^N_t)-f(X^N_0)-\int_0^t A_Nf(X^N_u)\,du$ is a martingale in the natural filtration of $X^N$.
2. For each such pair, $B_f:=\sup_N\|A_Nf\|_\infty<\infty$, and $\sup_{x\in K}|A_Nf(x)-Af(x)|\to0$ for every compact $K\subseteq E$.
3. The laws of $X^N_0$ converge weakly to $\mu$.
4. The path laws are C-tight (tight, with every subsequential weak limit concentrated on continuous paths), and satisfy compact containment: for every $\eta>0$ there is a compact $K\subseteq E$ such that $\inf_N\mathbb P(X^N_u\in K\text{ for all }0\le u\le T)\ge1-\eta$.

Then under every subsequential weak limit of the path laws, the coordinate process $X$ is almost surely continuous, has initial law $\mu$, and solves the $(A,\mu)$ martingale problem on $[0,T]$ in its natural filtration. This identifies a property of each limit law; it does not assert uniqueness or convergence of the whole sequence.

## Proof

**Localize the generator error.** Fix $(f,g)=(f,Af)\in\mathcal G$, $0\le s\le t\le T$, times $0\le r_1<\cdots<r_m\le s$, and $H\in C_b(E^m)$. Write $H_x=H(x(r_1),\ldots,x(r_m))$; constant tests are included. Define the path functional

$$
F(x)=H_x\left[f(x(t))-f(x(s))-\int_s^t g(x(u))\,du\right].
$$

The expectation with $X^N$ and $A_Nf$ in place of $x$ and $g$ is zero by hypothesis 1, since $H_{X^N}$ observes only the past up to $s$. Fix $0<\eta<1$ and take $K$ from hypothesis 4. The event $G_N=\{X^N_u\in K\text{ for all }u\le T\}$ is measurable: since $K$ is closed, right continuity lets us test the rational times in $[0,T)$ together with $T$. Put $I_N=\int_s^t(A_Nf-g)(X^N_u)\,du$. Splitting only the **error** over $G_N$ and its complement gives

$$
\begin{aligned}
|\mathbb E F(X^N)|
&=|\mathbb E[H_{X^N} I_N]|\\
&\le \mathbb E[|H_{X^N} I_N|\mathbf 1_{G_N}]
    +\mathbb E[|H_{X^N} I_N|\mathbf 1_{G_N^c}]\\
&\le (t-s)\|H\|_\infty\sup_{x\in K}|A_Nf(x)-g(x)|
    +(t-s)\|H\|_\infty(B_f+\|g\|_\infty)\eta .
\end{aligned}
$$

Indeed the integrand is bounded by the compact supremum on $G_N$ and by $B_f+\|g\|_\infty$ everywhere, while $\mathbb P(G_N^c)\le\eta$. With this $K$ fixed, let $N\to\infty$ in the first term, then let $\eta\downarrow0$ in the second. Thus $\mathbb E F(X^N)\to0$ without any uniform convergence on all of $E$. The martingale identity itself was not restricted to $G_N$, which can depend on observations after $s$.

**Pass to a limit law.** Let $P$ be the weak limit of the path laws along any convergent subsequence, and use the coordinate process $X_u(x)=x(u)$ on $(D,P)$. By C-tightness, $P(C([0,T],E))=1$. In the $J_1$ topology, evaluation at $0$ is continuous: every time change fixes $0$. Testing the initial coordinate against $C_b(E)$ therefore gives $P\circ X_0^{-1}=\mu$ by hypothesis 3.

Write $\mathcal F_v=\sigma(X_r:0\le r\le v)$. Fixed-time evaluations are Borel on $D$. For each $v\le T$, the map $(u,x)\mapsto x(u)$ on $[0,v]\times D$ is measurable for $\mathcal B([0,v])\otimes\mathcal F_v$: round $u$ up to the next point (including $u$ itself if it is a grid point) of a dyadic subdivision of $[0,v]$. Each rounded evaluation is a finite selection of coordinates up to $v$, and as the mesh goes to zero these evaluations converge to $x(u)$ by right continuity, also at $v$ where they equal $x(v)$. For $v=0$ this is just evaluation at $0$. Consequently integrals up to $v$ of bounded Borel functions of $x(u)$ are $\mathcal F_v$-measurable. In particular $F$ is Borel and

$$
|F(x)|\le \|H\|_\infty\bigl(2\|f\|_\infty+(t-s)\|g\|_\infty\bigr).
$$

If $x_n\to x$ in $J_1$ and $x$ is continuous, choose time changes $\lambda_n$ with $\sup_u|\lambda_n(u)-u|\to0$ and $\sup_u d(x_n(u),x(\lambda_n(u)))\to0$ for a compatible metric $d$ on $E$. Uniform continuity of $x$ on $[0,T]$ gives $\sup_u d(x_n(u),x(u))\to0$. Hence all the evaluations in $F$, including either endpoint, converge. For each $u$, continuity of $g$ gives $g(x_n(u))\to g(x(u))$; bounded convergence in time gives convergence of the integrals. This uses no global uniform continuity of $g$. By continuity of $f$ and $H$, $F$ is continuous at $x$. The continuous mapping theorem thus gives weak convergence of the laws of $F$ along the subsequence. Since $F$ is bounded, testing these laws with a bounded continuous function equal to the identity on its range yields

$$
\mathbb E_P F(X)=\lim_j\mathbb E F(X^{N_j})=0.
$$

**Recover the full natural past.** Write $M_v=f(X_v)-f(X_0)-\int_0^v g(X_u)\,du$. It is adapted by the measurability above and bounded on $[0,T]$. Set $Z=M_t-M_s$. For fixed past times let $Y=(X_{r_1},\ldots,X_{r_m})$. The finite signed measure $\nu(B)=\mathbb E_P[Z\mathbf 1_{\{Y\in B\}}]$ on $E^m$ integrates every bounded continuous $H$ to zero. For a nonempty closed set $L\subseteq E^m$, the continuous functions $(1-k\,d(\cdot,L))_+$, using a compatible product metric, decrease to $\mathbf 1_L$. Dominated convergence gives $\nu(L)=0$, also true for $L=\varnothing$. As $\nu(E^m)=0$, its zero sets form a Dynkin system. Closed sets form a generating $\pi$-system, so $\nu$ is zero on every Borel set.

Thus $\mathbb E_P[Z\mathbf 1_B]=0$ on every finite-time Borel cylinder $B$ up to $s$. These cylinders form a $\pi$-system (combine the two time lists) generating $\mathcal F_s$. The same zero-expectation class in $\mathcal F_s$ is a Dynkin system since $Z$ is integrable and $\mathbb E_P Z=0$ by the constant test. The $\pi$–$\lambda$ theorem gives the identity for all $B\in\mathcal F_s$, and bounded simple approximation gives it against every bounded $\mathcal F_s$-measurable test. This is the natural-filtration martingale property, for each core pair.

**Pass from the core to the graph.** For $(h,g)$ in the graph take a sequence $(f_m,g_m)\in\mathcal G$ as in the statement, with $C=\sup_m(\|f_m\|_\infty+\|g_m\|_\infty)$. The limit functions are bounded and Borel. Joint measurability on $[0,v]\times D$ gives an adapted, integrable compensated process also for $(h,g)$. For each path the endpoint terms converge pointwise and $\int_s^t g_m(X_u)\,du\to\int_s^t g(X_u)\,du$ by bounded convergence in time. After multiplication by any bounded $\mathcal F_s$-measurable test $U$, the compensated increments are bounded by $(2+T)C\|U\|_\infty$. Dominated convergence under $P$ now passes their zero expectations to $(h,g)$. This proves the assertion for every graph pair. The argument uses laws only: any realization of $P$, possibly on a different probability space from all the $X^N$, has the same cylinder identities and hence the same martingales in its own natural filtration.

## Why generator convergence is needed

Take $E=\mathbb R$, $X^N_u=0$ for all $u$, and $A_N=0$. Let

$$
f(x)=\begin{cases}
x^2\exp\bigl(1-1/(1-x^2)\bigr),& |x|<1,\\
0,& |x|\ge1.
\end{cases}
$$

This is smooth and compactly supported: $e^{-1/y}$ and all its derivatives tend to zero as $y\downarrow0$, so extending by zero gives smooth joins at $x=\pm1$. The factor multiplying $x^2$ is smooth and equals $1$ at $0$, so $\tfrac12 f''(0)=1$. On the real span of $f$ take $Ah=\tfrac12 h''$; rational multiples of $(f,Af)$ give a countable core since rational scalars approximate real scalars uniformly in both components. All approximating martingales vanish, the initial law is $\delta_0$, and the single continuous path law is C-tight with compact containment in $K=\{0\}$ for every $\eta>0$. The global bound in hypothesis 2 holds, but the local generator error on $\{0\}$ equals $1$ for $f$ at every $N$. In the limit the compensated process for $f$ is $-t$, whose expectation is not constant. It is not a martingale.

## Depends on

- [Skorokhod path space and its $J_1$ topology](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [C-tightness of path laws](../../convergence-of-measures/skorokhod-space/c-tightness-criterion.md)
- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [Continuous mapping at almost surely continuous points](../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Bounded convergence for finite measures](../../../MeasureTheory/integration/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Extension from a bounded-pointwise graph core](countable-bounded-pointwise-graph-core-for-marti.md)

## Expansion

The source question is to locate a published result, or a combination of results, supporting the compact-containment passage from locally uniform generator convergence to limit martingale identities and their bounded-pointwise graph-core extension. The proof above establishes those steps directly; it does not identify a theorem number for them.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>. Chapter 4 is the bibliographic lead; its coverage of this precise formulation is unverified.
