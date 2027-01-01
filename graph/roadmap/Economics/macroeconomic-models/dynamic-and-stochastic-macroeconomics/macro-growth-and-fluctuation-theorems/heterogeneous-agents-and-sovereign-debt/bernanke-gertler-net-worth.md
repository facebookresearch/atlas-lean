# Bernanke-Gertler agency costs and net worth

Under costly state verification, the optimal financial contract is standard debt, and the expected agency cost of a project does not increase with the borrower's net worth. Where projects are chosen by their net return, more net worth makes more of them worth financing, which lets net-worth shocks propagate output fluctuations.

**Setting.** A risk-neutral entrepreneur with net worth $w\ge0$ can undertake a project costing $x>w$ whose random gross return $\kappa\ge0$, with continuous distribution, is privately observed; outsiders are risk neutral with gross opportunity return $r>0$ and can verify $\kappa$ at cost $\gamma>0$. Contracts specify payments contingent on reports, at most the return that is available (limited liability), and a deterministic verification rule. A project can be financed if some incentive-compatible contract of this kind gives outsiders $r(x-w)$ on average after verification costs. Standard debt with the face value $D$ gives them $\mathbb{E}[\min(\kappa,D)]-\gamma\,\mathbb{P}(\kappa<D)$; the value $D=\infty$ is admitted and means that the return is always verified and seized. In the overlapping-generations general-equilibrium version, aggregate entrepreneurial net worth is accumulated from past returns.

**Theorem (Bernanke and Gertler 1989).**

1. If the project can be financed, then among incentive-compatible contracts with deterministic verification an optimal contract is standard debt: a fixed repayment $D$, with verification and seizure of the return exactly when the reported return is below $D$.
2. Restrict attention to projects that can be financed. On the branch of feasible standard debt with the smallest face value that covers the lender's required return, verification cost is nonincreasing in $w$ and is strictly decreasing when the decrease in the face value crosses an interval of strictly positive return probability. If $w\ge x$, the project can be self-financed without verification.
3. Let there be a continuum of entrepreneurs with different inputs $x$ and the same net worth $w$, and let a project be carried out exactly if it can be financed and $\mathbb{E}[\kappa]-rx$ covers its expected verification cost. Then the set of projects carried out, and with it aggregate investment, is nondecreasing in $w$. Investment rises strictly if a positive mass of projects becomes worth carrying out. If net worth increases with the output of the period before, a shock that lowers output thus lowers investment, or leaves it unchanged, in the next period. If lower investment lowers the output that follows, other inputs being fixed, the shock is passed on further.

**Remark.** The selection of projects is needed in 3. If a fixed set of projects is financed in any case, a larger $w$ can lower verification costs strictly while investment stays the same. The value $D=\infty$ in 1 can be needed if returns are unbounded: for an exponential return with mean $1$ and $\gamma=\frac12$, a finite $D$ gives outsiders $(1-e^{-D})/2$, and always verifying gives them $\frac12$.

## Expansion

- Incentive compatibility forces a constant repayment on the non-verification set; minimizing verification probability subject to lenders' break-even yields a lower-interval verification set, i.e. debt.
- Higher net worth lowers the required face value $D$, shrinking the verification region and the expected cost.
- A project that can be financed with some net worth can be financed with more, at no higher verification cost; so none drops out of the set in 3. Net worth depends on past output, which gives propagation.

## Depends on

None.

## Proof depends on

None.

## Sources

Original paper: Ben Bernanke and Mark Gertler (1989), Agency costs, net worth, and business fluctuations, American Economic Review 79(1), 14-31. Earlier working-paper version of this research, under a different title:

- [Bernanke and Gertler (1986), Agency Costs, Collateral, and Business Fluctuations, NBER working paper](https://doi.org/10.3386/w2015)
