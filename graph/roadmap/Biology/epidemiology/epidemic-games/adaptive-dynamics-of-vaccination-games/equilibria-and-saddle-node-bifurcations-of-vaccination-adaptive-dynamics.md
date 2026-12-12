# Equilibria and bifurcations of the adaptive dynamics of a vaccination game

**Game.** In the Bauch–Earn vaccination game an individual vaccinates with probability $P$ while the population uptake is $p$, and receives the [payoff](payoff.md)

$$E(P,p)=-rP-\pi(p)\,(1-P),$$

where $r$ is the relative risk of vaccination versus infection and $\pi$ is an [infection-risk function](is-risk-function.md) with herd-immunity threshold $p^\ast$: $\pi:\mathbb R\to\mathbb R$ is non-increasing on $[0,1]$, $\pi(0)=1$, $\pi(p)=0$ for $p\in[p^\ast,1]$, and $p^\ast\le1$. Here $\pi$ is also infinitely differentiable. If a fraction $\epsilon$ of the population plays $P$ and the rest plays $Q$, the uptake is $\epsilon P+(1-\epsilon)Q$. The [adaptive dynamics](adaptive-field.md) is $\dot Q=f(Q)$, where $f(Q)$ is the derivative of $P\mapsto E(P,\epsilon P+(1-\epsilon)Q)$ at $P=Q$; since $\pi$ is differentiable,

$$f(Q)=\pi(Q)-r-\epsilon\,\pi'(Q)\,(1-Q).$$

An *equilibrium* is a zero of $f$ in $[0,1]$. It is *stable* when $f'(P)<0$ and *unstable* when $f'(P)>0$. Unless stated otherwise, $0<r<1$ and $0\le\epsilon\le1$.

**Theorem.**

1. $f$ has a zero in $(0,p^\ast)$, and every equilibrium lies in $(0,p^\ast)$.
2. Let $\pi$ be convex on $[0,1]$.
    - There is exactly one equilibrium $P_0$, and $P_0\in(0,p^\ast)$. It is stable: $f>0$ on $[0,P_0)$, $f<0$ on $(P_0,1]$ and $f'(P_0)<0$. Moreover, for some $\delta,C,\alpha>0$, every solution of $\dot P=f(P)$ defined for $t\ge0$ with $|P(0)-P_0|<\delta$ satisfies $|P(t)-P_0|\le Ce^{-\alpha t}|P(0)-P_0|$.
    - Against residents playing $P_0$, no strategy pays more: $E\bigl(P,\epsilon P+(1-\epsilon)P_0\bigr)\le E(P_0,P_0)$ for every $P\in[0,1]$, strictly for $P\ne P_0$ when $\epsilon>0$. In the game at the fixed uptake $P_0$, for $\epsilon>0$, $E(P_0,P_0)<E(0,P_0)$.
    - Exactly one $x\in[0,1]$ has $\pi(x)=r$, and $x\le P_0$.
    - The equilibrium decreases strictly in $r$ and increases strictly in $\epsilon$. For $r_1<r_2$, the equilibria $P_1$ at $r_1$ and $P_2$ at $r_2$ satisfy $P_2<P_1$. For $\epsilon_1<\epsilon_2$, the equilibria $P_1$ at $\epsilon_1$ and $P_2$ at $\epsilon_2$ satisfy $P_1<P_2$.
    - For each $\epsilon$, exactly one $P_1\in[0,1]$ has $\pi(P_1)-\epsilon\pi'(P_1)(1-P_1)=1$. It lies in $[0,p^\ast)$, and it is $0$ exactly when $\epsilon=0$. Every equilibrium for every $r$ exceeds it, and for every $\delta>0$ there is $r_1\in(0,1)$ such that the equilibria for $r_1<r<1$ are below $P_1+\delta$.
    - Suppose $\pi>0$ on $[0,p^\ast)$, and $a\le P\le b$ for every equilibrium $P$ for every $r$ and $\epsilon$. Then $a\le0$ and $p^\ast\le b$.
3. If $f'(P)\ne0$ at every equilibrium $P$, there are finitely many equilibria and their number is odd. An equilibrium is stable exactly when an even number of equilibria lie below it.
4. Write $g(P)=\pi(P)-\epsilon\pi'(P)(1-P)$ and $h(P)=\frac{\pi(P)-r}{\pi'(P)(1-P)}$.
    - For each $\epsilon$, the pairs $(r,P)$ with $0<r<1$ and $P$ an equilibrium are the points $(g(P),P)$ with $P\in[0,1]$ and $0<g(P)<1$.
    - For each $r$, the pairs $(\epsilon,P)$ with $0\le\epsilon\le1$ and $P$ an equilibrium are of two kinds. The first are the points $(h(P),P)$ with $P\in[0,1]$, $\pi'(P)(1-P)\ne0$ and $0\le h(P)\le1$. The second are the points $(\epsilon,P)$ with $0\le\epsilon\le1$, $P\in[0,p^\ast)$, $\pi'(P)=0$ and $\pi(P)=r$.
    - Suppose $f'(P)\ne0$ at every equilibrium $P$ for $r_c\in(0,1)$ and $\epsilon_c\in[0,1]$. Then there is $\eta>0$ such that, for every real $r$ with $|r-r_c|<\eta$, the field for $r$ and $\epsilon_c$ has a nonzero derivative at each of its zeros in $[0,1]$, and as many zeros in $[0,1]$ as for $r_c$. The same holds, with some $\eta$, for the field for $r_c$ and every real $\epsilon$ with $|\epsilon-\epsilon_c|<\eta$.

    Let $P_c$ be an equilibrium for $r_c\in(0,1)$ and $\epsilon_c\in[0,1]$. The next two statements describe the zeros of the field near $P_c$.

    - Suppose $f'(P_c)\ne0$. Then there are $\delta>0$ with $(P_c-\delta,P_c+\delta)\subseteq(0,1)$ and $\eta>0$ with the following property. For every real $r$ with $|r-r_c|<\eta$, the field for $r$ and $\epsilon_c$ has exactly one zero in $(P_c-\delta,P_c+\delta)$, and its derivative has the sign of $f'(P_c)$ on that interval. The same holds, with some $\delta$ and $\eta$, for every real $\epsilon$ with $|\epsilon-\epsilon_c|<\eta$ and the field for $r_c$ and $\epsilon$.
    - Suppose $f'(P_c)=0$ and $f''(P_c)\ne0$. Then there are $\delta>0$ with $(P_c-\delta,P_c+\delta)\subseteq(0,1)$ and $\eta>0$ such that $P_c$ is the only zero of $f$ in $(P_c-\delta,P_c+\delta)$. Moreover, for every real $r$ with $0<|r-r_c|<\eta$, the field for $r$ and $\epsilon_c$ has, on that interval:
        - exactly two zeros when $(r-r_c)f''(P_c)>0$, one on each side of $P_c$ and with derivatives of opposite signs;
        - no zeros when $(r-r_c)f''(P_c)<0$.

      If also $\pi'(P_c)\ne0$, the same holds for the field for $r_c$ and $\epsilon$, with some $\delta$ and $\eta$, and with $(\epsilon-\epsilon_c)f''(P_c)\pi'(P_c)$ in place of $(r-r_c)f''(P_c)$.
5. Suppose $\pi>0$ on $[0,p^\ast)$. Then for every $\delta>0$ there is $r_0\in(0,1)$ such that every equilibrium for every $0<r<r_0$ and $0\le\epsilon\le1$ lies in $(p^\ast-\delta,p^\ast)$.

## Remarks

The source's claims beyond the statement above:

- Of the convex case: "If $\pi$ is convex then it has a unique stable (Nash) equilibrium, which is decreasing as a function of the relative risk $r$, but increasing as a function of the proportion $\epsilon$. In addition, it belongs to the interval $\bigl[\pi^{-1}(r),\ \min\bigl\{p^\ast, \pi'^{-1}\bigl(\frac{1-r}{\epsilon}\bigr)\bigr\}\bigr]$" (Theorem 3.1 (ii)).
- On bounds: "no general claims (independent of $r$ and $\epsilon$) can be made about the upper or lower bounds of the equilibrium $P_0$, since as $r \to 0$, $P_0 \to p^\ast$ and $P_0 \to 0$ as $r \to 1$" (Remark 3.2). For $\epsilon > 0$ the equilibria instead stay above $P_1 > 0$ and tend to it as $r \to 1$ (item 2); the source's Section 4.1 gives the equilibria at $r = 1$ as the solutions of $\pi(P) - 1 = \epsilon\pi'(P)(1-P)$.
- On Nash equilibria: "When an equilibrium is unique, it is stable and therefore Nash; deviating from it would result in a loss to the individual" (paragraph after Lemma 3.4).
- On bifurcations in $r$: "The only type of bifurcations that happens is saddle-node, i.e. appearance of a degenerate equilibrium and its subsequent change into a stable-unstable-pair or a merge of a stable-unstable pair into a degenerate equilibrium and its disappearance" (Observation 4.1).
- On bifurcations in $\epsilon$: "Varying $\epsilon$ results in saddle-node bifurcations of (3.1)" (Lemma 4.4).

## Sources

- N. A. Balabanova and M. H. Duong, *Adaptive dynamics for individual payoff game-theoretic models of vaccination*, arXiv:2411.09519v3 (2024), <https://doi.org/10.48550/arXiv.2411.09519>; locators refer to this version:
    - eqs. (2.3) and (2.6) for $E$ and $f$;
    - Theorem 3.1 and Remark 3.3 for items 1 and 2;
    - the paragraph after Lemma 3.4, for an equilibrium being Nash when deviating from it is a loss;
    - Lemma 3.4 for item 3;
    - Observation 4.1, Lemma 4.2, Observation 4.3 and Lemma 4.4 for item 4;
    - Remark 3.2 for the limits and the absence of bounds independent of $r$ and $\epsilon$, where the limit as $r\to1$ is given as $0$, and with $\pi>0$ on $[0,p^\ast)$ in place of the source's $0<\pi<1$ on $[0,1]$;
    - Section 4.1 for the equilibria at $r=1$, which solve $\pi(P)-1=\epsilon\pi'(P)(1-P)$.

  Published version: Journal of Dynamics and Games 16(0) (2026), 15–32, <https://doi.org/10.3934/jdg.2025037>. Standard, and not stated in the cited source: the exponential decay estimate (Lyapunov's indirect method); the conditions $f'(P_c)\ne0$, $f''(P_c)\ne0$ and $\pi'(P_c)\ne0$ for persistence and saddle-node bifurcation; and the persistence of the number of equilibria when all are hyperbolic. Not stated in the cited source either: the comparison $E(P_0,P_0)<E(0,P_0)$, and the points with $\pi'(P)=0$ in the diagram in $\epsilon$.
