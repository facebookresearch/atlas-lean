# Poisson limit of the type-1 population

This page is about the size of the advantageous type-1 population in the two-type model of clonal evolution in a growing tumour. It asks how that population behaves at large times after a time shift, and how it splits into families, each founded by a separate advantageous mutation.

**Model.** Type-0 tumour cells divide at rate $a_0$ and die at rate $b_0$, with $\lambda_0=a_0-b_0>0$. Each type-0 cell mutates to an advantageous type 1 at rate $u_1$, and type-1 cells grow with net rate $\lambda_1>\lambda_0$. Idealise the type-0 population as $Z_0^*(t)=V_0e^{\lambda_0t}$ for all $t\in\mathbb R$, with $V_0$ exponential of rate $\lambda_0/a_0$, and take $a_0=a_1=1$. Let $Z_1^*(t)$ be the number of type-1 cells at time $t$ in this model. Let $\alpha=\lambda_0/\lambda_1\in(0,1)$, and let $s_{1/2}=\lambda_0^{-1}\log\big(\lambda_0^2/(u_1\lambda_1)\big)$ be the median time of the first type-1 mutation whose lineage survives. Write $c_\alpha=\alpha\lambda_0\lambda_1^{-\alpha}\Gamma(\alpha)$, where $\Gamma$ is the gamma function.

**Theorem.** As $t\to\infty$, $e^{-\lambda_1(t-s_{1/2})}Z_1^*(t)\to\bar V_1$, where $\bar V_1$ is the sum of the points of a Poisson process on $(0,\infty)$ with mean measure $\bar\rho(x,\infty)=c_\alpha V_0\,x^{-\alpha}$; the constant $c_\alpha$ depends on $\lambda_0,\lambda_1$ only, not on $u_1$. Each point is the contribution of one type-1 family (one founding advantageous mutation).

## Expansion

A successful type-1 mutation arising at time $s$ grows to $We^{\lambda_1(t-s)}$ with $W$ exponential, and mutations arrive at rate proportional to $e^{\lambda_0s}$. The image of this Poisson process under $s\mapsto We^{-\lambda_1s}$ has intensity proportional to $x^{-\alpha-1}dx$.

## Sources

- H.-R. Tung, R. Durrett, "Signatures of neutral evolution in exponentially growing tumors: A theoretical perspective", PLoS Computational Biology 17 (2021) e1008701, Limit theorems, Theorem 1, <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140.
