# Equilibria and bifurcations of the adaptive dynamics of a vaccination game

**Game.** In the Bauch–Earn vaccination game an individual vaccinates with probability $P$ while the population uptake is $p$. The payoff is

$$E(P,p)=-rP-\pi(p)\,(1-P),$$

where $0<r<1$ is the relative risk of vaccination versus infection, and $\pi(p)$ is the probability that an unvaccinated individual is eventually infected at uptake $p$: $\pi$ is smooth and non-increasing on $[0,1]$, $\pi(0)=1$, $\pi(p)>0$ for $p<p^\ast$ and $\pi(p)=0$ for $p\ge p^\ast$, the herd-immunity threshold. (The source lists $0<\pi(p)<1$ on all of $[0,1]$ among its assumptions; that contradicts $\pi(0)=1$ and $\pi=0$ beyond $p^\ast$. The page keeps its part $\pi>0$ below $p^\ast$ and drops $\pi<1$, which no clause uses.) If a fraction $\epsilon\in[0,1]$ of the population plays $P$ and the rest plays $Q$, then $p=\epsilon P+(1-\epsilon)Q$, and the adaptive dynamics $\dot P=\partial_PE(P,\epsilon P+(1-\epsilon)Q)\big|_{P=Q}$ is the scalar ODE

$$\dot P=f(P):=\pi(P)-r-\epsilon\,\pi'(P)\,(1-P).$$

**Theorem.**

1. There is at least one equilibrium in $(0,p^\ast)$, since $f(0)=(1-r)-\epsilon\pi'(0)>0$ and $f(1)=-r<0$.
2. If $\pi$ is convex, there is a unique equilibrium $P_0$; it is stable, no individual gains by deviating from it in the payoff (2.3) of the source, $E\bigl(P,\epsilon P+(1-\epsilon)P_0\bigr)\le E(P_0,P_0)$ for every $P\in[0,1]$ (the source's "Nash"), it is decreasing in $r$ and increasing in $\epsilon$, and

    $$P_0\in\bigl[\pi^{-1}(r),\ p^\ast\bigr),$$

    where $\pi^{-1}(r)$ is the point $x\in[0,1]$ with $\pi(x)=r$.

3. For general $\pi$, if all equilibria are non-degenerate, their number is odd and they alternate between stable and unstable, starting with a stable one at the lowest uptake.
4. As $r$ or $\epsilon$ varies, bifurcations occur only at degenerate equilibria ($f'(P)=0$). The bifurcation diagram in $r$ is the graph of $P\mapsto\pi(P)-\epsilon\pi'(P)(1-P)$ rotated by $\pi/2$ and cut off at the levels $0$ and $1$; at the uptakes $P$ with $\pi'(P)\neq0$, the diagram in $\epsilon$ is likewise the rotated graph of $P\mapsto\frac{\pi(P)-r}{\pi'(P)(1-P)}$ cut off at $0$ and $1$.

For convex $\pi$, as $r\to0$ the equilibrium $P_0$ tends to $p^\ast$, and for $\epsilon=0$, where $P_0=\pi^{-1}(r)$, it tends to $0$ as $r\to1$; so $0<P_0<p^\ast$, and $0$ and $p^\ast$ are the best bounds on $P_0$ independent of $r$ and $\epsilon$: if $a\le P_0\le b$ for every $r\in(0,1)$ and $\epsilon\in[0,1]$, then $a\le0$ and $p^\ast\le b$ (the source's Remark 3.2, with Theorem 3.1).

## Remarks

The source's Remark 3.2 states that $P_0\to0$ as $r\to1$, with no restriction on $\epsilon$; this fails for $\epsilon>0$, see the Expansion. The source's own Section 4.1 gives the equilibria at $r=1$ as the solutions of $\pi(P)-1=\epsilon\pi'(P)(1-P)$.

The source leaves implicit that $\pi$ is positive below $p^\ast$, which its description of $p^\ast$ as the uptake beyond which $\pi$ turns zero and its assumption $0<\pi<1$ suggest (Section 3, assumptions on $\pi$); see the Expansion for why the limit as $r\to0$ needs it.

The source's Section 4.2 states that $\pi'(P)(1-P)$ vanishes only for $P>p^\ast$, and its Observation 4.3 describes the whole diagram in $\epsilon$ as the rotated graph; both fail where $\pi'$ vanishes below $p^\ast$, see the Expansion.

The source's Observation 4.1 and Lemma 4.4 state that the only bifurcations are saddle-node bifurcations, in which a degenerate equilibrium appears and turns into a stable–unstable pair, or such a pair merges into a degenerate equilibrium and disappears, with no condition at the degenerate equilibrium; this can fail, see the Expansion.

The source calls the unique equilibrium a Nash equilibrium: "When an equilibrium is unique, it is stable and therefore Nash; deviating from it would result in a loss to the individual" (after Lemma 3.4), the individual's payoff being (2.3), with a fraction $\epsilon$ of the population playing $P$ and the rest playing $P_0$; in the game $E(P,p)$ at the fixed uptake $p=P_0$ it is not one for $\epsilon>0$, see the Expansion.

Theorem 3.1 (ii) also bounds $P_0$ by $(\pi')^{-1}\bigl(\frac{1-r}{\epsilon}\bigr)$, which is undefined, see the Expansion.

## Depends on

- [Fitness Gradient](../../../population-dynamics/adaptive-dynamics-and-selection-mutation-models/classification-of-adaptive-dynamics-singular-str/fitness-gradient.md)

## Expansion

Equilibria solve $\pi(P)-r=\epsilon\pi'(P)(1-P)$. The left side decreases from $1-r$ at $P=0$ to $-r$ beyond $p^\ast$; the right side is non-positive and vanishes beyond $p^\ast$, so the graphs cross in $(0,p^\ast)$. Convexity of $\pi$ makes $f$ strictly decreasing ($f'=(1+\epsilon)\pi'-\epsilon\pi''(1-P)<0$ where $\pi'<0$), giving uniqueness and stability; implicit differentiation of $f(P_0;r,\epsilon)=0$ gives the monotonicity in $r$ and $\epsilon$, and evaluating the sign of $f$ at the endpoints of the stated interval localizes $P_0$. For general $\pi$, $f$ is positive at $0$ and negative at $1$, so its simple zeros alternate in the sign of $f'$, i.e. between stable and unstable, and their number is odd. Since $f$ depends affinely on $r$ (and on $\epsilon$), a parameter change can only shift the graph, so equilibria are born or destroyed only at tangencies, that is at degenerate equilibria, and solving $f=0$ for the parameter (for $\epsilon$, where $\pi'\neq0$) gives the bifurcation curves as rotated graphs. Since $\pi(0)=1>r$, $\pi^{-1}(r)>0$, so item 2 gives $0<P_0<p^\ast$; and if $a\le P_0\le b$ for every $r$ and $\epsilon$, letting $r\to0$ gives $p^\ast\le b$, and letting $r\to1$ at $\epsilon=0$ gives $a\le0$.

Derived here, not stated in the source. With $\pi(p)=(1-p)^2$ ($p^\ast=1$) and $\epsilon=1$, $f(P)=3(1-P)^2-r$, whose equilibrium $1-\sqrt{r/3}$ exceeds $1-1/\sqrt3>2/5$ for every $r<1$, so $P_0\not\to0$ as $r\to1$. If $\pi$ vanishes from some $q<p^\ast$ on, every equilibrium lies below $q$, so the limit as $r\to0$ needs $\pi>0$ below $p^\ast$. Where $\pi'(P)=0$ and $\pi(P)=r$ for some $P<p^\ast$, $f(P)=0$ for every $\epsilon$, and the diagram in $\epsilon$ also contains the line through $P$: with $\pi(p)=1-\frac{12}{7}p+\frac{30}{7}p^2-\frac{25}{7}p^3$ ($p^\ast=1$, $\pi'(p)=-\frac37(5p-2)^2$) and $r=\frac{27}{35}$, $P=\frac25$ is an equilibrium for every $\epsilon$. Where $\pi(P)=c-K(1-P)^{-1/\epsilon}$ on an interval ($K>0$, $\epsilon>0$), $\pi(P)-\epsilon\pi'(P)(1-P)=c$ there, so for $r=c$ every point of that interval is an equilibrium. In the game $E(P,p)$ at the fixed uptake $p=P_0$, for $\epsilon>0$, $\pi(P_0)-r=\epsilon\pi'(P_0)(1-P_0)<0$, so $E(0,P_0)>E(P_0,P_0)$. The bound $(\pi')^{-1}\bigl(\frac{1-r}{\epsilon}\bigr)$ of Theorem 3.1 (ii) is undefined: $\pi$ is non-increasing, so $\pi'\le0$, and $\pi'$ never takes the positive value $\frac{1-r}{\epsilon}$.

## Sources

- Nataliya Balabanova, Manh Hong Duong, "Adaptive dynamics for individual payoff game-theoretic models of vaccination", arXiv (2024). Section 2 (game and adaptive dynamics, payoff (2.3)), Section 3 (assumptions on $\pi$, Theorem 3.1, Remark 3.2, Lemma 3.4 and the paragraph after it), Section 4 (Observations 4.1 and 4.3, Lemmas 4.2 and 4.4). <https://doi.org/10.48550/arXiv.2411.09519>. Published version: Journal of Dynamics and Games 16(0) (2026), 15–32, <https://doi.org/10.3934/jdg.2025037>; locators above refer to the arXiv version.
