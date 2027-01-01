# Garicano-Rossi-Hansberg knowledge hierarchies and inequality

In a competitive knowledge economy, agents sort by knowledge into workers, possibly self-employed agents and managers; teams are positively sorted, and cheaper communication allows a wider span of control at a given knowledge of the workers. Its effect on the relative earnings of top managers depends on who is compared.

**Setting.** Agents have knowledge $z\in[0,1]$ with continuous positive density. Each agent has one unit of time; a production worker draws one problem per unit time with difficulty distributed by a continuous distribution $F$ with positive density, and solves it iff its difficulty is at most $z$. Unsolved problems are passed to a manager at time cost $h\in(0,1)$ each, so a manager of knowledge $z_m$ leading workers of knowledge $z_p$ supervises

$$
n=\frac{1}{h\,(1-F(z_p))}
$$

workers, and the team produces $nF(z_m)$. Consider two-layer organizations with competitive wages $w(z)$.

**Theorem (Garicano and Rossi-Hansberg 2006).** A competitive equilibrium exists and is efficient. There are thresholds $0<z_0\le z_1<1$ such that agents below $z_0$ are workers, agents in $[z_0,z_1)$ are self-employed and agents above $z_1$ are managers; the worker assigned to a manager rises with manager knowledge, and the span $n$ and manager earnings increase in $z_m$. At a given worker knowledge $z_p$, a fall in $h$ raises the span $n$. Its effect on the earnings of top managers relative to others depends on the comparison group, other managers or workers, and on how workers are reassigned. For example, let knowledge and difficulty both be uniform on $[0,1]$. A fall of $h$ from $0.9$ to $0.8$ then raises the earnings of the top manager relative to the least able manager, $w(1)/w(z_1)$, from about $1.56$ to about $1.86$, but lowers them relative to the least able worker, $w(1)/w(0)$, from about $15.6$ to about $9.3$.

## Expansion

- Show the planner's problem is an assignment problem with supermodular team output, giving positive sorting of workers to managers.
- Derive occupational thresholds from indifference between roles and characterize wages by the envelope condition.
- Prove existence and efficiency by decentralizing the planner's solution.
- Differentiate the equilibrium system in $h$ to compute the effects on spans and top earnings, for the given distributions and separately against other managers and against workers.
- In the uniform example, worker $z\le z_0$ has the manager $m(z)=z_1+h(z-z^2/2)$, with $m(z_0)=1$, and earns $m(z)-h(1-z)(z_1+z)$; that manager earns $z_1+z$, and $w(z)=z$ on $[z_0,z_1]$. Continuity at $z_0$ gives $z_0+z_1=1/h$, so $w(1)=1/h$ and $w(0)=(1-h)z_1$.

## Depends on

- [Assignment economy of worker skills to jobs](skill-job-assignment-economy.md)

## Proof depends on

None.

## Sources

- [Garicano and Rossi-Hansberg (2006), Organization and Inequality in a Knowledge Economy, Quarterly Journal of Economics 121, 1383-1435](https://doi.org/10.1162/qjec.121.4.1383)
