# Expected cost of institutional reward and punishment in finite populations

**Model.** A well-mixed population of $N$ players, cooperators (C) and defectors (D), plays the donation game (benefit $b$, cost $c$, with $b>c$) or a public goods game (group size $n$, multiplication factor $r$ with $1<r<n$, cost $c$). In both games the payoff difference $\Pi_C(i)-\Pi_D(i)=\delta<0$ does not depend on the number $i$ of cooperators: $\delta=-(c+\frac{b}{N-1})$ for the donation game and $\delta=-c\big(1-\frac{r(N-n)}{n(N-1)}\big)$ for the public goods game. An institution raises each cooperator's payoff by $\theta$ (reward) or lowers each defector's payoff by $\theta$ (punishment), paying $\theta$ per incentivized individual per generation. Strategies update by the pairwise-comparison (Fermi) rule with selection intensity $\beta$, giving a birth–death chain on $\{0,\dots,N\}$ with transition probabilities $u_{i,i\pm1}=\frac{i(N-i)}{N^2}\big(1+e^{\mp\beta(\delta+\theta)}\big)^{-1}$. With $\mathcal N=(I-U)^{-1}$ the fundamental matrix of the transient states and mutants arising equally from either absorbing state, the expected total cost is

$$
E_r(\theta)=\theta\sum_{i=1}^{N-1}\frac{n_{1i}+n_{N-1,i}}{2}\,i\quad\text{(reward)},\qquad E_p(\theta)=\theta\sum_{i=1}^{N-1}\frac{n_{1i}+n_{N-1,i}}{2}\,(N-i)\quad\text{(punishment)}.
$$

Write $H_N=\sum_{j=1}^{N-1}1/j$.

**Theorem.** For both reward and punishment, with $N\ge2$ and $\delta<0$:
1. For $\beta\ge0$, $\theta\mapsto E(\theta)$ is smooth on $\mathbb R$.
2. For every finite $N\ge2$, every $\beta\ge0$ and every $\theta\ge0$,

$$
\frac{N^2\theta}{2}\Big(H_N+\frac{1}{N-1}\Big)\le E(\theta)\le N(N-1)\theta\,(H_N+1).
$$

3. Fix $\theta>0$ and $\beta\ge0$. In the donation game assume $b>c>0$; in the public goods game assume a fixed group size $n\ge2$, $1<r<n$ and $c>0$. As $N\to\infty$, $E(\theta)\big/\big(\tfrac{N^2\theta}{2}(\ln N+\gamma)\big)\to1+e^{-\beta|\theta-c|}$ for the donation game and $\to1+e^{-\beta|\theta-c(1-r/n)|}$ for the public goods game, where $\gamma$ is the Euler–Mascheroni constant.
4. In the weak-selection limit, for $N\ge2$, $\delta<0$ and $\theta\ge0$, $E(\theta)\to N^2\theta H_N$ as $\beta\to0$ from either side.

## Remarks

The source's claims beyond the statement above.

> We consider non-neutral selection, i.e. β>0 (under neutral selection, there is no need to use incentives).

— Duong and Han (2021), §2(b)(ii).

> $1+e^{-\beta|\theta-c|}e^{\beta cr/n}$

— Duong and Han (2021), Theorem 3.1(II), eq. (3.3), the public goods game.

## Sources

- Manh Hong Duong, The Anh Han, "Cost efficiency of institutional incentives for promoting cooperation in finite populations", Proc. R. Soc. A 477 (2021), 20210568: §2 (cooperation dilemmas, institutional incentives and cost of incentives; smoothness in §2(b)); Theorem 3.1 (I)–(III), eqs. (3.2)–(3.4). <https://doi.org/10.1098/rspa.2021.0568>
- The same work as arXiv:2103.01131v1: Theorem 3.1(1)–(4), eq. (11). <https://doi.org/10.48550/arXiv.2103.01131>
