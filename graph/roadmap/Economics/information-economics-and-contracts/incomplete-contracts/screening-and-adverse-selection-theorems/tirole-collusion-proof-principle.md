# Tirole collusion-proofness principle in hierarchies

In a principal–supervisor–agent hierarchy where supervisor and agent can sign enforceable side contracts, the principal loses nothing by offering only collusion-proof contracts, and the optimal one pays the supervisor for reporting against the agent exactly what the agent would bribe.

**Setting.** The agent's cost type is $\beta\in\{\beta_L,\beta_H\}$, $\Delta\beta=\beta_H-\beta_L>0$, with $\Pr(\beta_L)=\nu\in(0,1)$; producing $q\ge0$ gives the agent $t-\beta q$ and the principal $V(q)-t-s$, with $V$ strictly concave. With probability $\xi\in(0,1)$ the supervisor observes hard evidence of $\beta$, which can be withheld but not forged; otherwise it observes nothing. The supervisor is risk neutral with limited liability $s\ge0$ and outside utility $0$. A side transfer $y\ge0$ from agent to supervisor is worth $ky$ to the supervisor, $k\in(0,1]$. A grand contract maps the supervisor's report and the agent's report to $(q,t,s)$.

**Theorem (Tirole 1986).** (i) Collusion-proofness principle: for every grand contract and every side-contracting continuation equilibrium, there is a collusion-proof grand contract, under which no side contract is signed in equilibrium, that gives the principal the same expected payoff. (ii) At the optimum, if the output $\bar q_H$ assigned to a high-cost report without evidence is positive, the supervisor's reward for revealing evidence of $\beta_L$ is

$$
s_L=k\,\Delta\beta\,\bar q_H,
$$

the value to the supervisor of the rent the efficient agent would forgo, and the supervisor receives $s=0$ otherwise.

## Expansion

- Show any side contract can be replicated by the principal, who offers the coalition's equilibrium outcome directly; the transfer cost $k\le1$ makes this weakly cheaper.
- Write the coalition incentive constraint $s_L\ge k\,\Delta\beta\,\bar q_H$ and note limited liability makes rewards costly.
- Minimize supervisor payments subject to this constraint, which binds at the optimum.

## Depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)

## Proof depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)

## Sources

Original article: Tirole, J. (1986), Hierarchies and Bureaucracies: On the Role of Collusion in Organizations, Journal of Law, Economics, and Organization 2.

- [Hierarchies and bureaucracies (working paper, 1985)](http://dspace.mit.edu/handle/1721.1/63684)
