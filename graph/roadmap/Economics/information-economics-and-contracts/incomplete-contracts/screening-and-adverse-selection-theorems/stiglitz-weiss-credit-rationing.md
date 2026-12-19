# Stiglitz–Weiss equilibrium credit rationing

If borrowers differ in risk and a higher loan rate drives out the safer ones, the lender's expected return need not rise with the rate, so a competitive loan market can settle at a rate where demand exceeds supply.

**Setting.** Each borrower needs a loan $B>0$, pledges collateral $C\in[0,B)$ and has a project of risk type $\theta\in\Theta\subset\mathbb{R}$ with gross return $R\ge0$ distributed as $F(\cdot,\theta)$, all with the same finite mean. Higher $\theta$ means a mean-preserving spread: for $\theta_1>\theta_2$, $\int_0^yF(R,\theta_1)\,dR\ge\int_0^yF(R,\theta_2)\,dR$ for every $y\ge0$. At loan rate $r\ge0$ the borrower receives $\pi(R,r)=\max\{R-(1+r)B,-C\}$ and the bank $\rho(R,r)=\min\{R+C,(1+r)B\}$. A borrower applies iff $\mathbb{E}_\theta[\pi(R,r)]\ge0$.

**Theorem (Stiglitz and Weiss 1981).** (i) $\mathbb{E}_\theta[\pi(R,r)]$ is nondecreasing in $\theta$ and nonincreasing in $r$, so the applicant pool is $\{\theta\ge\hat\theta(r)\}$ with $\hat\theta$ nondecreasing in $r$. (ii) $\mathbb{E}_\theta[\rho(R,r)]$ is nonincreasing in $\theta$. Hence the bank's expected return

$$
\bar\rho(r)=\mathbb{E}\big[\rho(R,r)\mid\theta\ge\hat\theta(r)\big]
$$

can be non-monotone in $r$. (iii) If $\bar\rho$ attains its maximum at $r^*$ and loanable funds supplied at return $\bar\rho(r^*)$ fall short of loan demand at $r^*$, then $r^*$ is a competitive equilibrium rate with credit rationing: no bank gains by changing its rate, and some applicants are denied loans.

## Depends on

None.

## Proof depends on

None.

## Sources

Original article: Stiglitz, J. E. and Weiss, A. (1981), Credit Rationing in Markets with Imperfect Information, American Economic Review 71.

- [Stiglitz and Weiss, Macro-Economic Equilibrium and Credit Rationing (1987 working paper)](https://doi.org/10.3386/w2164)
