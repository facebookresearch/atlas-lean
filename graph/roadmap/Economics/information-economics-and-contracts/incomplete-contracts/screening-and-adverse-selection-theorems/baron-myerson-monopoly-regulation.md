# Baron–Myerson regulation of a monopolist with unknown costs

When a regulator cannot observe a monopolist's marginal cost, the optimal mechanism prices at a virtual marginal cost that exceeds true cost for every type but the most efficient one, and leaves the firm an information rent that decreases with its cost.

**Setting.** The firm's marginal cost $\theta\in[\underline\theta,\overline\theta]$, $0<\underline\theta<\overline\theta$, is private, with distribution $F$ and continuous density $f>0$; fixed cost is known and set to $0$. Gross consumer surplus $V$ is twice differentiable with inverse demand $P=V'$ strictly decreasing, continuous on $[0,\infty)$ and $P(q)\to 0$. A mechanism specifies output $q(\theta)\ge0$ and payment $T(\theta)$ to the firm; profit is $\Pi(\theta)=T(\theta)-\theta q(\theta)$. The regulator maximizes $\mathbb{E}[V(q)-T+\alpha\Pi]$ with weight $\alpha\in[0,1)$ on profit, subject to incentive compatibility and $\Pi(\theta)\ge 0$. Assume the virtual cost $\theta+(1-\alpha)\frac{F(\theta)}{f(\theta)}$ is nondecreasing.

**Theorem (Baron and Myerson 1982).** In the optimal mechanism, $q^*(\theta)=0$ if $P(0)\le\theta+(1-\alpha)\frac{F(\theta)}{f(\theta)}$, and otherwise $q^*(\theta)$ is the unique solution of

$$
P(q^*(\theta))=\theta+(1-\alpha)\frac{F(\theta)}{f(\theta)}.
$$

The rent is $\Pi^*(\theta)=\int_\theta^{\overline\theta}q^*(s)\,ds$, which is nonincreasing with $\Pi^*(\overline\theta)=0$. Among types with $q^*(\theta)>0$, price equals marginal cost if and only if $\theta=\underline\theta$. If $P(0)\le\underline\theta$, all types shut down and there is no transaction price.

## Depends on

- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)

## Proof depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)
- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)

## Sources

- [Baron, D. P. and Myerson, R. B. (1982), Regulating a Monopolist with Unknown Costs, Econometrica 50, 911–930](https://www.jstor.org/stable/1912769)
