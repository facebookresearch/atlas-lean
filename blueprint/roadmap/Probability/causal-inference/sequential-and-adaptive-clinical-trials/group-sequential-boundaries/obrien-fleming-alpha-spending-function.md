# O'Brien–Fleming alpha-spending function

The Lan–DeMets O'Brien–Fleming-type alpha-spending function allocates very little Type I error probability to early interim analyses by evaluating the two-sided standard normal tail at $z_{\alpha/2} / \sqrt{t}$.

**Definition.** Fix a two-sided significance level $\alpha \in (0, 1)$, let $\Phi : \mathbb{R} \to (0, 1)$ denote the standard normal cumulative distribution function, and let $z_{\alpha/2} = \Phi^{-1}(1 - \alpha/2) > 0$ be the upper $(\alpha/2)$-quantile. The **Lan–DeMets O'Brien–Fleming-type alpha-spending function** $\alpha_{\mathrm{OF}}^* : [0, 1] \to [0, \alpha]$ is defined by

$$\alpha_{\mathrm{OF}}^*(t) = \begin{cases} 0, & t = 0, \\[1ex] 2 - 2\,\Phi\Bigl(\dfrac{z_{\alpha/2}}{\sqrt{t}}\Bigr), & t \in (0, 1]. \end{cases}$$

For one-sided testing at level $\alpha \in (0, 1/2)$, the corresponding one-sided spending function is $1 - \Phi(z_\alpha / \sqrt{t})$ for $t \in (0, 1]$ and $0$ at $t = 0$.

## Depends on

- [Alpha-spending function](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/is-alpha-spending-function.md)

## Proof depends on

None.

## Sources

- K. K. G. Lan and D. L. DeMets, "Discrete sequential boundaries for clinical trials", *Biometrika* 70(3) (1983), 659–663, Section 3 ($\alpha_1^*(t)$ approximating O'Brien–Fleming boundaries), <https://doi.org/10.1093/biomet/70.3.659>.
- C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical Trials*, Chapman & Hall/CRC (2000), Chapter 7, <https://doi.org/10.1201/9780367805326>.
