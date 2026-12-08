# Fast excess-risk rates for Lipschitz and low-noise losses

For empirical risk minimization with an $L$-Lipschitz loss satisfying $P(f - f^*)^2 \le B \, P(\ell_f - \ell_{f^*})$ ($B \ge 1$), excess risk concentrates at $O(r/B + (L + B) x / n)$, while under Massart's margin condition in VC classification the expected excess risk improves to $O(\frac{V}{n h}(1 + \log\frac{n h^2}{V}))$ when $h > \sqrt{V / n}$.

1. **Bartlett–Bousquet–Mendelson Corollary 5.3 (Lipschitz loss on $[-1, 1]$-valued classes).** Let $n \ge 1$, let $\mathcal{F}$ be a class of functions mapping $\mathcal{X}$ into $[-1, 1]$, and let $\ell$ be a loss function with attainable population minimizer $f^* \in \mathcal{F}$ that is $L$-Lipschitz ($L > 0$) in its first argument and satisfies $P(f - f^*)^2 \le B \, P(\ell_f - \ell_{f^*})$ for all $f \in \mathcal{F}$ with constant $B \ge 1$. Let $\hat{f} \in \arg\min_{f \in \mathcal{F}} P_n \ell_f$ be an empirical risk minimizer, and let $\psi$ be a sub-root function obeying $\psi(r) \ge B L \, \mathbb{E} R_n\bigl(\{\,f \in \mathcal{F} : L^2 P(f - f^*)^2 \le r\,\}\bigr)$. Then for every $x > 0$ and every $r \ge \psi(r)$, with probability at least $1 - e^{-x}$,

$$
P(\ell_{\hat{f}} - \ell_{f^*}) \le \frac{705 r}{B} + \frac{(11 L + 27 B) x}{n}.
$$

2. **Massart–Nédélec VC classification rate (Equation (7) and Equation (22)).** In binary classification over a VC class $\mathcal{S}$ of VC dimension $V \ge 1$ under the family $\mathcal{P}(h, \mathcal{S})$ of distributions whose Bayes classifier $s^*$ lies in $\mathcal{S}$ and satisfies Massart's margin condition $|2\eta(x) - 1| \ge h > 0$ almost surely, the empirical risk minimizer $\hat{s}$ obeys the piecewise expected excess-risk bound (Equation (7))

$$
\sup_{P \in \mathcal{P}(h, \mathcal{S})} \mathbb{E}_P\bigl[\ell(s^*, \hat{s})\bigr] \le \begin{cases} \kappa \sqrt{\dfrac{V}{n}}, & \text{if } h \le \sqrt{\dfrac{V}{n}}, \\[10pt] \kappa \dfrac{V}{n h} \left(1 + \log\dfrac{n h^2}{V}\right), & \text{if } h > \sqrt{\dfrac{V}{n}}, \end{cases}
$$

for a universal constant $\kappa > 0$, alongside the multiplicative high-probability tail bound of Equation (22).

## Depends on

- [Bernstein class condition for fast excess-risk rates](bernstein-class-condition.md)
- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](bbm-localized-rademacher-fixed-point-bound.md)
- [Empirical risk minimization under a uniform deviation bound](../../risk-le-add-two-mul-of-forall-abs-sub-le.md)

## Proof depends on

- [Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound](bbm-localized-rademacher-fixed-point-bound.md)
- [Dudley's entropy integral bound for empirical Rademacher complexity](../dudley-entropy-integral-for-rademacher-complexity.md)
- [Rademacher complexity of VC classes without a logarithmic factor](../rademacher-complexity-of-vc-classes-by-chaining.md)

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Corollary 5.3. <https://doi.org/10.1214/009053605000000282>
- P. Massart and É. Nédélec, *Risk bounds for statistical learning*, The Annals of Statistics 34(5) (2006), 2326–2366, Equations (7) and (22) and Theorem 2. <https://doi.org/10.1214/009053606000000786>
