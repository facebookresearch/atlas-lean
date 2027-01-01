# DeMarzo-Sannikov optimal contract in continuous-time agency

With Brownian cash flows the agent can divert, the optimal long-term contract tracks the agent's continuation value, pays at an upper boundary, liquidates at zero, and is implemented by equity, debt and a credit line.

**Setting.** Cumulative cash flow is $dY_t=\mu\,dt+\sigma\,dZ_t$ with $\mu>0$, $\sigma>0$. The agent privately observes $Y$ and can divert cash, keeping $\lambda\in(0,1]$ per dollar. The agent is risk neutral with discount rate $\gamma$, the principal with rate $r$, and $\gamma>r>0$. The agent has limited liability and outside value $0$; liquidation gives the principal $L\in[0,\mu/r)$.

**Theorem (DeMarzo and Sannikov 2006).** The optimal contract is described by the agent's continuation value $W_t$, which evolves as

$$
dW_t=\gamma W_t\,dt-dI_t+\lambda\,(dY_t-\mu\,dt),
$$

where $I$ is cumulative compensation. The principal's value $b$ is concave on $[0,W^1]$ and solves

$$
r\,b(W)=\mu+\gamma W\,b'(W)+\tfrac{1}{2}\lambda^2\sigma^2 b''(W),\qquad b(0)=L,\quad b'(W^1)=-1,\quad b''(W^1)=0.
$$

Compensation is paid only when $W_t$ reaches $W^1$, which reflects $W$; the project is liquidated when $W_t$ hits $0$. The contract is implemented by giving the agent a fraction $\lambda$ of equity, long-term debt with coupon $x=\mu-\gamma C^L$, and a credit line with limit $C^L=W^1/\lambda$ and interest rate $\gamma$; dividends are paid when the balance is zero, and default occurs when the line is exhausted.

## Expansion

- Use martingale representation to write the agent's continuation value and show that incentive compatibility requires sensitivity at least $\lambda$ to cash-flow shocks.
- Derive the principal's HJB equation and show that its concave solution with the stated boundary conditions exists and is unique, giving $W^1$.
- Verify optimality by a verification argument for the reflected diffusion with absorption at $0$.
- Map $W_t=W^1-\lambda M_t$ to the credit-line balance $M_t$ and check that the balance dynamics match equity, debt coupon and credit-line terms.

## Depends on

None.

## Proof depends on

None.

## Sources

- [P. M. DeMarzo, Y. Sannikov, Optimal Security Design and Dynamic Capital Structure in a Continuous-Time Agency Model, Journal of Finance 61 (2006) 2681–2724](https://doi.org/10.1111/j.1540-6261.2006.01002.x)
