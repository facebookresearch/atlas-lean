# Itoh incentives to help in multi-agent situations

With two agents who can help each other, inducing help requires team-based pay, and when the first unit of help costs nothing at the margin but raises the partner's success probability, specialization is never optimal.

**Setting.** Agents $i=1,2$ choose own effort $a_i\ge0$ and help $b_i\ge0$ on the partner's task. Task $i$ succeeds, $x_i=1$, with probability $p(a_i,b_j)\in(0,1)$, independently across tasks given efforts; $p$ is differentiable and increasing in each argument. Agent utility is $u(w_i)-v(a_i,b_i)$ with $u$ strictly increasing, strictly concave, differentiable, and $v$ twice differentiable, convex, with $v_{bb}>0$. Wages $w_i(x_i,x_j)$ lie in the interior of the domain of $u$. A risk-neutral principal values each success at $V>0$, and agents' choices are characterized by first-order conditions. Specialization means $w_i$ does not depend on $x_j$.

**Theorem (Itoh 1991).**

1. If $p_b>0$ and $v_b>0$ wherever $b>0$, any contract inducing $b_i>0$ in equilibrium has $w_i(x_i,1)\ne w_i(x_i,0)$ for some $x_i$.
2. Suppose the best specialization contract induces own effort $a^*>0$, and $v_b(a^*,0)=0$, $p_b(a^*,0)>0$. Then a contract with team-based pay inducing positive help yields strictly higher expected profit than every specialization contract.

## Expansion

- Part 1: under specialization agent $i$'s pay is independent of $b_i$, so with $v_b>0$ the agent sets $b_i=0$.
- Part 2: add weight $\varepsilon$ on the partner's success; help rises at rate proportional to $p_b/v_{bb}$, a first-order gain.
- By conditional independence the extra risk premium is of order $\varepsilon^2$, and own-effort incentives are restored by a second-order adjustment.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Itoh (1991), Incentives to Help in Multi-Agent Situations, Econometrica 59, 611–636](https://doi.org/10.2307/2938221)
