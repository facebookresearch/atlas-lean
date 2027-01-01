# Grandmont endogenous competitive cycles

In the perfect-foresight monetary overlapping-generations economy, deterministic equilibrium cycles of many periods and chaotic equilibria can arise when the old are much more risk averse than the young, through period-doubling bifurcations of the backward dynamics. A comparison of risk aversion alone does not give them; the backward map must have the shape described below.

**Setting.** Population is constant; each consumer lives two periods with endowment $(e_1,e_2)$, $e_1>0$, $e_2\ge0$, and utility $u(c_1)+v(c_2)$, $C^2$, strictly increasing and strictly concave; money stock $M>0$ is constant. With $A(m)=m\,u'(e_1-m)$, strictly increasing, and $B(m)=m\,v'(e_2+m)$, a sequence of real balances $m_t\in(0,e_1)$ is a perfect-foresight monetary equilibrium iff $A(m_t)=B(m_{t+1})$, i.e. $m_t=\chi(m_{t+1})$ with backward map $\chi=A^{-1}\circ B$, which is defined where $B(m)$ lies in the range of $A$ (everywhere on $(0,e_1)$ if $u'(0^+)=\infty$). Relative risk aversion is $R_1(c)=-cu''(c)/u'(c)$ for the young and $R_2(c)=-cv''(c)/v'(c)$ for the old.

**Theorem (Grandmont 1985).**

1. Periodic points of $\chi$ of period $k$ are exactly the $k$-periodic monetary equilibria.
2. For a smooth family of backward maps with an interior fixed point, a transverse crossing of $\chi'(m^*)=-1$ with nonzero flip coefficient $\chi'''(m^*)/6+(\chi''(m^*)/2)^2$ gives a nearby two-cycle on one side of the crossing.
3. If the backward map is a continuous self-map of an invariant interior interval and has a point of least period three there, it has points of every least period and an uncountable scrambled set. Grandmont constructs cycles for specified preferences; the requisite map properties must be verified for that family, not inferred from a comparison of risk-aversion levels alone.

## Expansion

- $A$ is strictly increasing, and $B$ is increasing where $R_2(e_2+m)\,m/(e_2+m)<1$ and decreasing where this quantity exceeds $1$. So $B$ is unimodal on $(0,e_1)$ when the quantity crosses $1$ exactly once, from below, for example if $e_2>0$ and $R_2$ is a constant greater than $1+e_2/e_1$. Then $\chi$ is unimodal as well, provided that $B$ takes its values in the range of $A$. High $R_2$ alone is not enough: if $e_2=0$ and $R_2=2$ is constant, then up to a constant factor $B(m)=1/m$, which is strictly decreasing.
- Compute $\chi'(m^*)=B'(m^*)/A'(m^*)$ and show, for the specified family, that it decreases through $-1$ as $R_2$ rises, giving the first flip bifurcation.
- Use the theory of unimodal maps: where the specified family has a period-three orbit, it yields all periods by Sharkovskii's theorem and Li-Yorke chaos.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Grandmont (1985), On Endogenous Competitive Business Cycles, Econometrica 53(5), 995-1045](https://doi.org/10.2307/1911010)
