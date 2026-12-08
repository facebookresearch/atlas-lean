# Expected cost of institutional reward and punishment in finite populations

**Model.** A well-mixed population of $N$ players, cooperators (C) and defectors (D), plays the donation game (benefit $b$, cost $c$, with $b>c$) or a public goods game (group size $n$, multiplication factor $r$ with $1<r<n$, cost $c$). In both games the payoff difference $\Pi_C(i)-\Pi_D(i)=\delta<0$ does not depend on the number $i$ of cooperators: $\delta=-(c+\frac{b}{N-1})$ for the donation game and $\delta=-c\big(1-\frac{r(N-n)}{n(N-1)}\big)$ for the public goods game. An institution raises each cooperator's payoff by $\theta$ (reward) or lowers each defector's payoff by $\theta$ (punishment), paying $\theta$ per incentivized individual per generation. Strategies update by the pairwise-comparison (Fermi) rule with selection intensity $\beta$, giving a birth–death chain on $\{0,\dots,N\}$ with transition probabilities $u_{i,i\pm1}=\frac{i(N-i)}{N^2}\big(1+e^{\mp\beta(\delta+\theta)}\big)^{-1}$. With $\mathcal N=(I-U)^{-1}$ the fundamental matrix of the transient states and mutants arising equally from either absorbing state, the expected total cost is

$$
E_r(\theta)=\theta\sum_{i=1}^{N-1}\frac{n_{1i}+n_{N-1,i}}{2}\,i\quad\text{(reward)},\qquad E_p(\theta)=\theta\sum_{i=1}^{N-1}\frac{n_{1i}+n_{N-1,i}}{2}\,(N-i)\quad\text{(punishment)}.
$$

Write $H_N=\sum_{j=1}^{N-1}1/j$.

**Theorem.** For both reward and punishment:
1. $\theta\mapsto E(\theta)$ is smooth on $\mathbb R$.
2. For every finite $N$,

$$
\frac{N^2\theta}{2}\Big(H_N+\frac{1}{N-1}\Big)\le E(\theta)\le N(N-1)\theta\,(H_N+1).
$$

3. As $N\to\infty$, $E(\theta)\big/\big(\tfrac{N^2\theta}{2}(\ln N+\gamma)\big)\to1+e^{-\beta|\theta-c|}$ for the donation game, where $\gamma$ is the Euler–Mascheroni constant, and $\to1+e^{-\beta|\theta-c|}e^{\beta cr/n}$ for the public goods game. The page assumes $\theta\le c(1-r/n)$ for the public-goods limit. The page assumes $\theta>0$ for this ratio.
4. In the weak-selection limit, $\lim_{\beta\to0}E(\theta)=N^2\theta H_N$.

## Remarks

**The source's claims beyond the statement above.** M. H. Duong and T. A. Han, arXiv:2103.01131v1, Theorem 3.1(3), eq. (11): "$1 + e^{-\beta|\theta-c|}e^{\beta c \frac{r}{n}}$ for PGG".

## Sources

- Manh Hong Duong, The Anh Han, "Cost efficiency of institutional incentives in finite populations", arXiv:2103.01131: Section 2 (cooperation dilemmas, institutional incentives and cost of incentives); Section 3: Theorem 3.1, parts (1)–(4). <https://doi.org/10.48550/arXiv.2103.01131>
