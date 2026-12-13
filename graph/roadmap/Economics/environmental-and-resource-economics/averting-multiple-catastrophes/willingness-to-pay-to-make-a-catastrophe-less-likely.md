# Willingness to pay to make a catastrophe less likely

In the [multiple-catastrophe model](multiple-catastrophe-model-and-willingness-to-pay.md), *alleviating catastrophe $i$ by probability $p \in [0, 1]$* replaces its arrival rate $\lambda_i$ by $(1 - p)\lambda_i$ and leaves everything else unchanged; let $\kappa_{i,p}$ denote the cumulant-generating function of the resulting model. The willingness to pay $w_i(p) \in [0, 1)$ for this is the permanent fraction of consumption whose sacrifice, combined with the alleviation, leaves welfare unchanged, so that $w_i(1) = w_i$; put $B_i(p) = (1 - w_i(p))^{1-\eta} - 1$ and $B_i = B_i(1)$.

**Theorem.** For every $p \in [0, 1]$, welfare after the alleviation is finite, $B_i(p) = p B_i$, and

$$
w_i(p) = 1 - \big[1 + p\big((1 - w_i)^{1-\eta} - 1\big)\big]^{\frac{1}{1-\eta}}.
$$

**Proof.** The model page's standing assumptions $\eta > 1$ and $\delta - \kappa(1-\eta) > 0$ are in force; the logarithmic case $\eta = 1$ is not covered here. If $\lambda_i = 0$, alleviation changes nothing: $\kappa_{i,p} = \kappa$, so welfare is unchanged, $w_i(p) = 0 = w_i$ and $B_i(p) = 0 = pB_i$, and the formula holds. Assume now $\lambda_i > 0$. Put $\theta = 1 - \eta < 0$ and

$$
M_i = \mathbb{E}\, e^{-\theta\varphi_{i,1}} = \mathbb{E}\, e^{(\eta - 1)\varphi_{i,1}} \in [1, \infty];
$$

it is at least $1$ because $\varphi_{i,1} \ge 0$ and $\eta > 1$. Welfare in the model is finite by assumption, so $\kappa(\theta) < \delta$; in particular $\kappa(\theta)$ is finite, and since its term $\lambda_i(M_i - 1)$ with $\lambda_i > 0$ is then finite, $M_i < \infty$. By the definition of the cumulant-generating function,

$$
\kappa_{i,p}(\theta) = \kappa(\theta) - p\lambda_i(M_i - 1) \le \kappa(\theta) < \delta,
$$

so by the welfare formula of the model page welfare after the alleviation is finite and equals $1/\big((1 - \eta)(\delta - \kappa_{i,p}(\theta))\big)$. Sacrificing the fraction $w$ of consumption multiplies $C_t^{1-\eta}$ by $(1 - w)^{1-\eta}$, so $w_i(p)$ is determined, as for $w_S$ on the model page, by

$$
(1 - w_i(p))^{1-\eta} = \frac{\delta - \kappa_{i,p}(\theta)}{\delta - \kappa(\theta)} = 1 + p\,\frac{\lambda_i(M_i - 1)}{\delta - \kappa(\theta)}.
$$

The right side is at least $1$ (it equals $1$ at $p = 0$, and also when $M_i = 1$, that is, when the jumps of type $i$ are almost surely $0$), so $w_i(p) \in [0, 1)$ is well defined. At $p = 1$ this gives $B_i = \lambda_i(M_i - 1)/(\delta - \kappa(\theta))$, hence $B_i(p) = pB_i$, and solving for $w_i(p)$ gives the displayed formula.

The source motivates the definition by Poisson thinning: colouring each arrival of type $i$ independently with probability $p$ splits it into independent Poisson processes of rates $p\lambda_i$ and $(1-p)\lambda_i$, and alleviation by $p$ removes the first. The proof above uses only the definition through the arrival rate. The source proves the formula first for $p = 1/N$ and rational $p$ and extends it by continuity in $p$; the computation above gives it for every $p$ directly.

## Depends on

- [Multiple-catastrophe consumption model and willingness to pay](multiple-catastrophe-model-and-willingness-to-pay.md)

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online): Section IV.A.1 (alleviation by probability $p$ as setting the rate $\lambda_{1a} = p\lambda_1$ to zero, footnote 13), Section IV.A.2 (Result 6 and the definition of $B_i(p)$), and the proof of Result 6 in Appendix B.
