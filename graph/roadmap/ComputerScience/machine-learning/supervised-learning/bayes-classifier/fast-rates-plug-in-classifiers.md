# Fast learning rates for plug-in classifiers

Audibert and Tsybakov showed that plug-in classifiers based on local polynomial estimates attain excess risk of order n to the minus beta(1+alpha)/(2 beta + d) under a margin condition, possibly faster than one over n, and that this rate is minimax optimal.

**Theorem (Audibert–Tsybakov, 2007).** Let $(X, Y)$ take values in $\mathbb{R}^d \times \{0, 1\}$ with regression function $\eta(x) = \Pr[Y = 1 \mid X = x]$, and let $R(f) = \Pr[f(X) \ne Y]$ with Bayes classifier $f^*(x) = \mathbf{1}[\eta(x) \ge 1/2]$. Fix $\beta > 0$, $\alpha \ge 0$ and constants $L, C_0 > 0$ and density and support constants $0 < \mu_{\min} \le \mu_{\max}$, $c_0 \in (0, 1]$, $r_0 > 0$, and let $\mathcal{P}_\Sigma = \mathcal{P}_\Sigma(\beta, L, \alpha, C_0, \mu_{\min}, \mu_{\max}, c_0, r_0)$ be the class of joint distributions such that: (i) $\eta$ lies in the Hölder class $\Sigma(\beta, L, \mathbb{R}^d)$; (ii) the margin assumption $\Pr_X[0 < |\eta(X) - 1/2| \le t] \le C_0t^\alpha$ holds for all $t > 0$; (iii) the marginal of $X$ has a density with values in $[\mu_{\min}, \mu_{\max}]$ on its support, which is compact and $(c_0, r_0)$-regular, that is, $\mathrm{vol}(A \cap B(x, r)) \ge c_0\,\mathrm{vol}(B(x, r))$ for every $x$ in the support $A$ and $0 < r \le r_0$ (the strong density assumption; $c_0 \le 1$ is forced). Then:

1. (Upper bound, Theorem 3.3) For every $n \ge 1$, the plug-in classifier $\hat f_n = \mathbf{1}[\hat\eta_n \ge 1/2]$ built from the source's local polynomial estimator $\hat\eta_n$ of degree $\lfloor\beta\rfloor$ with bandwidth $h = n^{-1/(2\beta+d)}$ satisfies $\sup_{P \in \mathcal{P}_\Sigma}\mathbb{E}\,R(\hat f_n) - R(f^*) \le C\,n^{-\beta(1+\alpha)/(2\beta+d)}$, with $C$ depending only on the fixed constants.
2. (Lower bound, Theorem 3.5 and its proof in Section 6.2) If $\alpha > 0$ and $\alpha\beta \le d$, then for every $L > 0$ there are values of $C_0, \mu_{\min}, \mu_{\max}, c_0, r_0$, chosen so that the class contains the hard distributions constructed in the proof (the paper notes that $c_0$ can be prescribed), and a constant $C' > 0$ such that for every $n \ge 1$ and every classifier $\hat f_n$ built from $n$ samples, $\sup_{P \in \mathcal{P}_\Sigma}\mathbb{E}\,R(\hat f_n) - R(f^*) \ge C'\,n^{-\beta(1+\alpha)/(2\beta+d)}$. For these constants the rate of item 1 is therefore minimax optimal; no lower bound is claimed for every admissible choice of the constants, since a sufficiently restrictive choice can exclude the hard family.

The rate is faster than $n^{-1/2}$ when $\alpha\beta > d/2$ and faster than $n^{-1}$ (super-fast) when $\alpha\beta > d$; the lower bound of item 2 does not cover the super-fast regime $\alpha\beta > d$, where no matching lower bound is claimed.

## Expansion

Local polynomial estimators satisfy an exponential deviation inequality $\Pr[|\hat\eta_n(x) - \eta(x)| \ge \delta] \le C_1\exp(-C_2n^{2\beta/(2\beta+d)}\delta^2)$ uniformly in $x$, under the strong density assumption. The excess risk of a plug-in rule is $\mathbb{E}\bigl[|2\eta(X) - 1|\,\mathbf{1}[\hat f_n(X) \ne f^*(X)]\bigr]$, and a misclassification at $x$ requires $|\hat\eta_n(x) - \eta(x)| \ge |\eta(x) - 1/2|$. Splitting $\mathbb{R}^d$ into layers $\{2^{j-1}\delta_n < |\eta - 1/2| \le 2^j\delta_n\}$ with $\delta_n = n^{-\beta/(2\beta+d)}$ and using the margin condition on each layer gives the rate. The lower bound constructs a finite family of regression functions with bumps placed near the decision boundary and applies Assouad's lemma.

Key unstated prerequisites needed before this node is ready for formalization:

- Hölder classes, the Tsybakov margin condition and the strong density assumption.
- Exponential deviation bounds for local polynomial estimators.
- Peeling over layers of $|\eta - 1/2|$ and Assouad's lemma for the lower bound.

## Depends on

- [The Bayes classifier is optimal](is-bayes-estimator.md)

## Proof depends on

- [The Bayes classifier is optimal](is-bayes-estimator.md)
- [Bernstein class condition for fast excess-risk rates](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bernstein-class-condition.md)

## Sources

- J.-Y. Audibert and A. B. Tsybakov, "Fast learning rates for plug-in classifiers", The Annals of Statistics 35(2) (2007), 608–633, [doi:10.1214/009053606000001217](https://doi.org/10.1214/009053606000001217) (Theorem 3.3 for the plug-in upper bound; Theorem 3.5 for the minimax lower bound under $\alpha\beta \le d$, with the remark that it does not cover super-fast rates).
