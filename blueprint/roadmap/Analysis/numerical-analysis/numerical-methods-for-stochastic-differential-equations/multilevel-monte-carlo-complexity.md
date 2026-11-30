# Complexity of multilevel Monte Carlo

Let $P$ be a square-integrable random variable whose mean $\mathbb{E}[P]$ is wanted, and for $\ell = 0, 1, 2, \dots$ let $P_\ell$ be square-integrable approximations of $P$ computed with step $h_\ell = M^{-\ell} T$, for fixed $T > 0$ and an integer $M \ge 2$. Typically $P = f(X_T)$ for the solution $X$ of a stochastic differential equation and $P_\ell = f(\widehat X^{\ell}_T)$ for a time-stepping approximation with step $h_\ell$. Put $P_{-1} = 0$. The *multilevel estimator* with finest level $L$ is

$$Y = \sum_{\ell=0}^L Y_\ell,$$

where $Y_\ell$ are independent estimators of $\mathbb{E}[P_\ell - P_{\ell-1}]$, the estimator $Y_\ell$ being built from $N_\ell$ Monte Carlo samples, for instance the average of $N_\ell$ independent copies of $P_\ell - P_{\ell-1}$ with the fine and coarse approximations in each copy computed from the same underlying randomness. By telescoping, $\mathbb{E}[Y] = \mathbb{E}[P_L]$.

**Theorem.** Suppose that for every level $\ell$ and every sample size $N_\ell \ge 1$ there is such an estimator $Y_\ell$, the estimators of different levels independent, and that there are constants $\alpha \ge \tfrac12$, $\beta > 0$ and $c_1, c_2, c_3 > 0$ such that for all $\ell$:

1. $\bigl|\mathbb{E}[P_\ell - P]\bigr| \le c_1 h_\ell^{\alpha}$;
2. $\mathbb{E}[Y_0] = \mathbb{E}[P_0]$ and $\mathbb{E}[Y_\ell] = \mathbb{E}[P_\ell - P_{\ell-1}]$ for $\ell > 0$;
3. $\operatorname{Var}[Y_\ell] \le c_2\, N_\ell^{-1} h_\ell^{\beta}$;
4. the computational cost $C_\ell$ of $Y_\ell$ satisfies $C_\ell \le c_3\, N_\ell\, h_\ell^{-1}$.

Then there is a constant $c_4$ such that for every $0 < \epsilon < e^{-1}$ there are $L$ and $N_0, \dots, N_L$ for which the mean square error satisfies

$$\mathbb{E}\bigl[(Y - \mathbb{E}[P])^2\bigr] < \epsilon^2,$$

with total cost $C = \sum_{\ell=0}^L C_\ell$ bounded by

$$C \le \begin{cases} c_4\, \epsilon^{-2}, & \beta > 1, \\ c_4\, \epsilon^{-2} (\log \epsilon)^2, & \beta = 1, \\ c_4\, \epsilon^{-2-(1-\beta)/\alpha}, & 0 < \beta < 1. \end{cases}$$

The proof chooses $L$ so that the squared bias $(\mathbb{E}[P_L - P])^2$ is below $\epsilon^2/2$, and $N_\ell$ a constant multiple of $\epsilon^{-2} h_\ell^{(\beta+1)/2}$, rounded up, the constant depending on $\beta$ and, when $\beta \le 1$, on $L$, so that $\operatorname{Var}[Y] = \sum_\ell \operatorname{Var}[Y_\ell] \le \epsilon^2/2$, the variances adding because independent square-integrable levels are [uncorrelated](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Covariance.lean#L323 "ProbabilityTheory.IndepFun.covariance_eq_zero"); the cost estimate is then a geometric sum.

For Euler–Maruyama paths and a payoff $f$ with Lipschitz constant $c$, condition 3 needs a mean-square bound, not only the $L^1$ [strong order](strong-and-weak-order-of-convergence.md): under conditions on the coefficients for which $\mathbb{E}\bigl[(\widehat X^{\ell}_T - X_T)^2\bigr] = O(h_\ell)$ (strong order $\tfrac12$ in mean square), $\operatorname{Var}[P_\ell - P] \le c^2\, \mathbb{E}[(\widehat X^{\ell}_T - X_T)^2] = O(h_\ell)$, hence $\operatorname{Var}[P_\ell - P_{\ell-1}] = O(h_\ell)$ and $\beta = 1$; if moreover the bias is $O(h_\ell)$ (weak order $1$), $\alpha = 1$. Then root mean square error $\epsilon$ costs $O(\epsilon^{-2}(\log \epsilon)^2)$, against $O(\epsilon^{-3})$ for standard Monte Carlo with a single step size. A scheme whose fine–coarse differences have variance $O(h_\ell^2)$, as a scheme of strong order $1$ in mean square gives, has $\beta = 2 > 1$ and cost $O(\epsilon^{-2})$, the rate of unbiased Monte Carlo; Owen remarks that the Milstein scheme lowers the cost in this way.

## Depends on

Its statement uses only the notions recalled above.

## Proof depends on

- [Variance of a finite sum](../../../Probability/moments/variance-of-a-finite-sum/variance-sum.md), the covariance expansion of $\operatorname{Var}[\sum_\ell Y_\ell]$, whose cross terms vanish for the independent levels, giving $\operatorname{Var}[Y] = \sum_\ell \operatorname{Var}[Y_\ell]$; with the decomposition of the mean square error into variance plus squared bias.

## Sources

- M. B. Giles, Multilevel Monte Carlo path simulation, *Operations Research* 56 (2008), 607–617, doi:10.1287/opre.1070.0496, author copy <https://people.maths.ox.ac.uk/gilesm/files/OPRE_2008.pdf>: §3, Theorem 3.1 (conditions (i)–(iv) and the three-case complexity bound) with its proof, and §2, equations (4)–(5) (weak error $O(h_l)$ and mean-square error $O(h_l)$ of the Euler discretization under conditions on the coefficients) with the Lipschitz bound $V[P_l - P] \le c^2\, E[(\hat S - S_T)^2]$ that gives $\beta = 1$.
- M. B. Giles, Multilevel Monte Carlo methods, *Acta Numerica* 24 (2015), 259–328, author copy <https://people.maths.ox.ac.uk/gilesm/files/acta15.pdf>: §2.1 (Geometric MLMC), Theorem 1, the generalization with expected cost per level $C_\ell \le c_3 2^{\gamma\ell}$ and $\alpha \ge \tfrac12 \min(\beta, \gamma)$.
- A. B. Owen, *Monte Carlo theory, methods and examples*, Chapter 6, <https://artowen.su.domains/mc/Ch-processes.pdf>: §6.5, "Multilevel simulation", Theorem 6.2 (quoting Giles's Theorem 3.1) and the remarks on Euler–Maruyama and Milstein rates.
