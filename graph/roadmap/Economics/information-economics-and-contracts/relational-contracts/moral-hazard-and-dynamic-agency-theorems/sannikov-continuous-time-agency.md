# Sannikov continuous-time principal–agent problem

In continuous time with Brownian output, the agent's continuation value is a sufficient state; the principal's value solves an ordinary differential equation, and the optimal contract retires the agent when the continuation value reaches zero or an upper boundary.

**Setting.** Output follows $dX_t=A_t\,dt+\sigma\,dZ_t$, $\sigma>0$, with effort $A_t\in\mathcal{A}$, a compact set containing $0$. The agent's value is $\mathbb{E}\big[r\int_0^\infty e^{-rt}(u(C_t)-h(A_t))\,dt\big]$ and the principal's is $\mathbb{E}\big[r\int_0^\infty e^{-rt}(dX_t-C_t\,dt)\big]$, $r>0$. Here $u:[0,\infty)\to[0,\infty)$ is increasing, concave, $C^2$, $u(0)=0$, $u'(c)\to0$; $h$ is increasing, convex, $h(0)=0$, with $h'(a)\ge\gamma_0>0$ for $a>0$. Retirement profit is $F_0(W)=-u^{-1}(W)$ and $\gamma(a)=\min\{y:a\in\arg\max_{a'}(ya'-h(a'))\}$.

**Theorem (Sannikov 2008).** The continuation value of any contract satisfies

$$
dW_t=r\big(W_t-u(C_t)+h(A_t)\big)\,dt+rY_t\big(dX_t-A_t\,dt\big),
$$

and effort is incentive compatible iff $A_t\in\arg\max_a(Y_ta-h(a))$ almost everywhere. In the nontrivial Sannikov contracting case, with a feasible positive effort, an active continuation region, retirement promises in the range of $u$, and the paper's admissibility and regularity conditions, the optimal concave value $F$ on $[0,W_{gp}]$ satisfies

$$
F''(W)=\min_{a\in\mathcal{A}\setminus\{0\},\,c\ge0}\frac{F(W)-a+c-F'(W)(W-u(c)+h(a))}{r\gamma(a)^2\sigma^2/2}
$$

with $F(0)=0$, $F(W_{gp})=F_0(W_{gp})$, $F'(W_{gp})=F_0'(W_{gp})$. The optimal contract starts at $W_0\in\arg\max F$ (or at the agent's required value if larger), uses $a(W_t)$, $c(W_t)$ and $Y_t=\gamma(a(W_t))$ from the minimizers, and retires the agent when $W_t$ hits $0$ or $W_{gp}$.

## Expansion

- Martingale representation yields the law of motion of $W_t$; a one-shot comparison gives the incentive condition.
- Solve the boundary value problem by shooting from $F(0)=0$ on the slope and selecting the solution that touches $F_0$ tangentially.
- Verify optimality by showing $G_t=r\int_0^te^{-rs}(A_s-C_s)ds+e^{-rt}F(W_t)$ is a supermartingale under any incentive-compatible contract and a martingale under the candidate.

## Depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Proof depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Sources

- [Sannikov (2008), A Continuous-Time Version of the Principal–Agent Problem, Review of Economic Studies 75, 957–984](https://doi.org/10.1111/j.1467-937x.2008.00486.x)
