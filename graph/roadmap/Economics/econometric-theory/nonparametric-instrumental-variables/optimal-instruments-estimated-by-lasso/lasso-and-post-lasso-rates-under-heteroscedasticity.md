# Rates for Lasso and post-Lasso with non-Gaussian, heteroscedastic errors

*Setting.* For each $n$, observations $(x_i, d_i)$, $i = 1, \dots, n$, are independent, not necessarily identically distributed, and follow the first-stage regressions $d_{il} = D_l(x_i) + v_{il}$, $E[v_{il} \mid x_i] = 0$, $l = 1, \dots, k_e$, of [sparse models for optimal instruments](sparse-optimal-instruments-and-lasso.md), with $p = p_n$ technical instruments $f_i$, sparsity $s = s_n$, and a fixed number $k_e$ of endogenous variables. Write $\bar E[g_i] = n^{-1}\sum_{i=1}^n E[g_i]$, $\tilde d_{il} = d_{il} - \bar E[d_{il}]$, $\|g_i\|_{2,n} = (E_n g_i^2)^{1/2}$,

$$
\hat\Upsilon^0_l = \operatorname{diag}(\hat\gamma^0_{l1}, \dots, \hat\gamma^0_{lp})
$$

for the ideal loadings, and $a_n \lesssim_P b_n$ for $a_n = O_P(b_n)$ as $n \to \infty$; a bound on $\max_{l \le k_e}$ is a bound uniform in $l$.

*Condition RF.* For a sequence $K_n$, uniformly in $n$:

1. $$
    \max_{l \le k_e, j \le p}\bigl(\bar E[\tilde d_{il}^2] + \bar E[|f_{ij}^2\tilde d_{il}^2|] + 1/\bar E[f_{ij}^2v_{il}^2]\bigr) \lesssim 1;
    $$

2. $\max_{l \le k_e, j \le p}\bar E[|f_{ij}^3v_{il}^3|] \lesssim K_n$;
3. $K_n^2\log^3(p \vee n) = o(n)$ and $s\log(p \vee n) = o(n)$;
4. $\max_{i \le n, j \le p} f_{ij}^2\, s\log(p \vee n)/n \to 0$ in probability, and

    $$
    \max_{l \le k_e, j \le p}\bigl(|(E_n - \bar E)[f_{ij}^2v_{il}^2]| + |(E_n - \bar E)[f_{ij}^2\tilde d_{il}^2]|\bigr) \to 0
    $$

    in probability.

*Penalty.* Fix $c > 1$ and a sequence $\gamma = \gamma_n \to 0$ with $\log(1/\gamma) \lesssim \log(p \vee n)$, and set $\lambda = 2c\sqrt n\,\Phi^{-1}(1 - \gamma/(2k_ep))$, with $\Phi$ the standard normal distribution function. Penalty loadings $\hat\Upsilon_l$ are *asymptotically valid* if, almost surely, $\ell\hat\Upsilon^0_l \le \hat\Upsilon_l \le u\hat\Upsilon^0_l$ entrywise for random $0 < \ell \le 1 \le u$ with $\ell \to 1$ and $u \to u'$ in probability, for a constant $u' \ge 1$. Let

$$
\bar C = \max_{l \le k_e}\{\|\hat\Upsilon^0_l\|_\infty\|(\hat\Upsilon^0_l)^{-1}\|_\infty\}(uc + 1)/(\ell c - 1),
$$

and write $\kappa_C$, $\phi_{\min}(m)$ and $\phi_{\max}(m)$ for the restricted and sparse eigenvalues of $E_n[f_if_i']$.

**Theorem.** Assume Conditions AS and RF, the penalty level above and asymptotically valid loadings.

1. (Lasso)

    $$
    \max_{l \le k_e}\|f_i'\hat\beta_{lL} - D_l(x_i)\|_{2,n} \lesssim_P \kappa_{\bar C}^{-1}\sqrt{s\log(k_ep/\gamma)/n}
    $$

    and

    $$
    \max_{l \le k_e}\|\hat\beta_{lL} - \beta_{l0}\|_1 \lesssim_P \kappa_{2\bar C}^{-2}\sqrt{s^2\log(k_ep/\gamma)/n}.
    $$

2. (post-Lasso) If, almost surely, $|\hat I_l \setminus \hat T_l| \lesssim 1 \vee |\hat T_l|$ for every $l$, then the post-Lasso estimator $\hat\beta_{lPL}$ satisfies

    $$
    \max_{l \le k_e}\|f_i'\hat\beta_{lPL} - D_l(x_i)\|_{2,n} \lesssim_P \mu\,\kappa_{\bar C}^{-1}\sqrt{s\log(k_ep/\gamma)/n}
    $$

    and

    $$
    \max_{l \le k_e}\|\hat\beta_{lPL} - \beta_{l0}\|_1 \lesssim_P \mu^2\kappa_{\bar C}^{-2}\sqrt{s^2\log(k_ep/\gamma)/n},
    $$

    where

    $$
    \mu^2 = \min_k\{\phi_{\max}(k)/\phi_{\min}(k + s) : k > 18\bar C^2 s\,\phi_{\max}(k)/\kappa_{\bar C}^2\}.
    $$

3. If moreover Condition SE holds, both estimators satisfy

    $$
    \max_{l \le k_e}\|\hat D_{il} - D_l(x_i)\|_{2,n} \lesssim_P \sqrt{s\log(p \vee n)/n},
    $$

    $$
    \max_{l \le k_e}\|\hat\beta_l - \beta_{l0}\|_2 \lesssim_P \sqrt{s\log(p \vee n)/n}
    $$

    and

    $$
    \max_{l \le k_e}\|\hat\beta_l - \beta_{l0}\|_1 \lesssim_P \sqrt{s^2\log(p \vee n)/n}.
    $$

## Depends on

- [Sparse models for optimal instruments and Lasso estimation](sparse-optimal-instruments-and-lasso.md)
- [Sublinearity of maximal sparse eigenvalues](sublinearity-of-maximal-sparse-eigenvalues.md)

## Proof depends on

No page prerequisites beyond those under Depends on.

## Sources

- A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, "Sparse models and methods for optimal instruments with an application to eminent domain", *Econometrica* 80(6):2369–2429, 2012, <https://doi.org/10.3982/ECTA9626>: Section 2.2 (equations (2.6)–(2.8)), Section 3.1 (Condition RF), Section 3.2 ((3.2), (3.3), Theorems 1 and 2, Corollary 1), and Appendix lemmas 5–10.
