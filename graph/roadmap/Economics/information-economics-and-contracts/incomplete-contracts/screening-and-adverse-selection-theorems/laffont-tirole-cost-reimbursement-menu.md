# Laffont–Tirole menu of linear cost-reimbursement contracts

When a regulator observes realized cost but not the firm's intrinsic efficiency or its cost-reducing effort, the optimal mechanism is a menu of linear cost-sharing contracts: the most efficient type chooses a fixed-price contract and all others exert less than first-best effort.

**Setting.** The firm's efficiency parameter $\beta\in[\underline\beta,\overline\beta]$ is private, with distribution $F$, continuous density $f>0$ and $F/f$ nondecreasing. Realized cost $C=\beta-e$ is observed; effort $e\ge0$ costs the firm $\psi(e)$, where $\psi$ is three times differentiable with $\psi(0)=\psi'(0)=0$, $\psi''>0$ and $\psi'''\ge 0$. The regulator reimburses $C$ and pays a net transfer $t$; the firm's utility is $U=t-\psi(e)$ and must be nonnegative. Welfare is $S-(1+\lambda)(C+t)+U$ with shadow cost of funds $\lambda>0$. First-best effort solves $\psi'(e^{FB})=1$; assume $\underline\beta>e^{FB}$ so costs stay positive.

**Theorem (Laffont and Tirole 1986).** The optimal effort $e^*(\beta)$ is the unique maximizer over $e\ge0$ of

$$
e-\psi(e)-\frac{\lambda}{1+\lambda}\frac{F(\beta)}{f(\beta)}\psi'(e),
$$

so $e^*(\underline\beta)=e^{FB}$ and $e^*(\beta)<e^{FB}$ for $\beta>\underline\beta$; the rent is $U^*(\beta)=\int_\beta^{\overline\beta}\psi'(e^*(s))\,ds$. The optimum is implemented by the menu of linear contracts

$$
t(\hat\beta,C)=a(\hat\beta)-b(\hat\beta)\big(C-C^*(\hat\beta)\big),\qquad b(\hat\beta)=\psi'(e^*(\hat\beta)),
$$

where $C^*(\beta)=\beta-e^*(\beta)$ and $a(\beta)=U^*(\beta)+\psi(e^*(\beta))$. The power $b$ is nonincreasing with $b(\underline\beta)=1$, a fixed-price contract.

## Expansion

- Reduce to a direct mechanism and use the envelope condition $U'(\beta)=-\psi'(e(\beta))$ with the participation constraint binding at $\overline\beta$.
- Substitute the rent and maximize pointwise; strict concavity follows from $\psi''>0$ and $\psi'''\ge0$.
- Verify that the contracts' convexity in $C$ (from $\psi'''\ge0$) makes truthful selection with cost $C^*(\beta)$ optimal for each type.

## Depends on

- [One-dimensional nonlinear pricing screening model](nonlinear-pricing-screening-model.md)

## Proof depends on

- [Virtual surplus and ironing](virtual-surplus-and-ironing.md)
- [Baron–Myerson regulation of a monopolist with unknown costs](baron-myerson-monopoly-regulation.md)

## Sources

- [Laffont and Tirole (1986), Using Cost Observation to Regulate Firms, Journal of Political Economy 94](https://doi.org/10.1086/261392)
