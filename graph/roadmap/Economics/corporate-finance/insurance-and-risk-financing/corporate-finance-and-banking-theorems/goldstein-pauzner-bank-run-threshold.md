# Goldstein-Pauzner unique bank-run threshold

With noisy private signals about bank fundamentals, a demand-deposit economy has a unique equilibrium in which depositors run below a signal threshold, so the probability of a run is pinned down by the deposit contract.

**Setting.** A unit continuum of depositors each deposits $1$; a fraction $\lambda\in(0,1)$ are impatient. The utility $u$ is increasing, concave and twice continuously differentiable with $u(0)=0$. The bank pays $r_1\in(1,\min\{1/\lambda,R\})$ on withdrawal at date 1, serving withdrawals in random order until its resources run out; whoever is not served, and whoever waits at an exhausted bank, gets $0$; long-term investment pays $R>1$ at date 2 with probability $p(\theta)$, where $E[p(\theta)]R>1$ and, below the upper region described next, $p$ is continuous and strictly increasing; below that region it yields $1$ if liquidated at date 1. The fundamental is $\theta\sim U[0,1]$; depositor $i$ observes $\theta_i=\theta+\varepsilon_i$ with $\varepsilon_i$ i.i.d. uniform on $[-\varepsilon,\varepsilon]$. For $\theta$ in a lower region withdrawing is dominant even if no other patient depositor withdraws. For $\theta$ in an upper region the date-2 return $R$ is certain, that is $p(\theta)=1$, and liquidation at date 1 also yields $R$, so the bank stays solvent whatever the withdrawals and waiting is dominant. Assume also that, for each contract $r_1$ considered, the equation below has a root $\theta^*(r_1)$ strictly between the lower and the upper region. (This can fail: with $\lambda=\tfrac12$, $r_1=1.9$, $R=3$ and $u(x)=1-e^{-x}$ the left side is negative even at $p=1$, and the right side is positive.)

**Theorem (Goldstein and Pauzner 2005).** Under these assumptions and the source's regularity conditions on $u$ and $p$, for each sufficiently small $\varepsilon>0$ there is a unique equilibrium, up to null sets of signals and with waiting at indifference; in it each patient depositor withdraws iff $\theta_i<\theta^*_\varepsilon(r_1)$. As $\varepsilon\to 0$, $\theta^*_\varepsilon(r_1)\to\theta^*(r_1)$, the unique solution of

$$
\int_{\lambda}^{1/r_1}\left[p(\theta^*)u\left(\frac{1-nr_1}{1-n}R\right)-u(r_1)\right]\,dn=\int_{1/r_1}^{1}\frac{u(r_1)}{nr_1}\,dn,
$$

and $\theta^*(r_1)$ is strictly increasing in $r_1$. Hence the ex ante run probability increases with the liquidity the deposit contract provides.

## Expansion

- Establish one-sided strategic complementarity: below the upper region, the payoff gain from waiting is decreasing in the withdrawing fraction $n$ while the bank is solvent. (In the upper region the bank liquidates at $R$ and waiting pays $(R-nr_1)/(1-n)$, which increases with $n$; there waiting is dominant.)
- Use the dominance regions and iterated elimination to show every equilibrium is a threshold equilibrium, and prove uniqueness of the threshold.
- Pass to the limit of vanishing noise, where the withdrawing fraction is uniform on $[\lambda,1]$ at the threshold, giving the indifference equation, and differentiate in $r_1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [I. Goldstein, A. Pauzner, Demand–Deposit Contracts and the Probability of Bank Runs, Journal of Finance 60 (2005) 1293–1327](https://doi.org/10.1111/j.1540-6261.2005.00762.x)
