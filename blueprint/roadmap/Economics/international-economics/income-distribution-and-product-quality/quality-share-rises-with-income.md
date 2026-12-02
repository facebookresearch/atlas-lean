# Share of a quality rises with income above the average quality

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md), fix any prices $p_j$ and suppose every $J_q$ ($q \in Q$) is nonempty. For an income $y \in \mathbb R$ let $\rho_q(y)$ be the fraction of consumers with income $y$ who buy a good of quality $q$, and $\rho_j(y) = \rho_{j|q}\,\rho_q(y)$ the fraction who buy variety $j \in J_q$, as in the model, and let

$$q_a(y) = \sum_{\omega \in Q}\omega\,\rho_\omega(y)$$

be the average quality bought by consumers with income $y$.

**Theorem.**

1. Each $\rho_q$ is differentiable on $\mathbb R$ and, for every variety $j \in J_q$,

    $$\frac{1}{\rho_j(y)}\frac{d\rho_j(y)}{dy} = \frac{1}{\rho_q(y)}\frac{d\rho_q(y)}{dy} = q - q_a(y).$$

    So $\rho_j$ is increasing at $y$ (positive derivative) if and only if $q > q_a(y)$.

2. If $Q = \{L, H\}$ with $L < H$, then $\rho_H$ is strictly increasing and $\rho_L$ is strictly decreasing on $\mathbb R$.

**Proof.** (1) For each $\omega \in Q$,

$$\bigl[\sum_{j \in J_\omega}e^{(y - p_j)\omega/\theta_\omega}\bigr]^{\theta_\omega} = e^{\omega y}A_\omega$$

with

$$A_\omega = \bigl[\sum_{j \in J_\omega}e^{-p_j\omega/\theta_\omega}\bigr]^{\theta_\omega} > 0,$$

which does not depend on $y$. Hence

$$\rho_q(y) = \frac{A_qe^{qy}}{\sum_{\omega \in Q}A_\omega e^{\omega y}}, \qquad \ln\rho_q(y) = \ln A_q + qy - \ln\sum_{\omega \in Q}A_\omega e^{\omega y},$$

which is differentiable with derivative

$$q - \sum_\omega\omega A_\omega e^{\omega y}/\sum_{\omega'}A_{\omega'}e^{\omega'y} = q - q_a(y).$$

Since $\rho_{j|q}$ does not depend on $y$, $\rho_j$ has the same logarithmic derivative. As $\rho_j(y) > 0$, the sign of $\rho_j'(y)$ is the sign of $q - q_a(y)$.

(2) With two qualities, $\rho_L(y), \rho_H(y) > 0$ and $\rho_L + \rho_H = 1$, so $q_a(y) = L\rho_L(y) + H\rho_H(y)$ lies strictly between $L$ and $H$. By (1), $\rho_H'(y) = \rho_H(y)(H - q_a(y)) > 0$ for every $y$, so $\rho_H$ is strictly increasing (a function with positive derivative on an interval is strictly increasing), and $\rho_L = 1 - \rho_H$ is strictly decreasing.

## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](nested-logit-quality-model.md)

## Proof depends on

- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section II.A, equation (5) and the definition of the average quality $q_a(y)$ on pp. 729–730 ("the fraction of individuals who purchase variety $j$ of quality $q$ rises with income if and only if $q > q_a(y)$"; with two quality levels, "the fraction of individuals who purchase high-quality products rises with income at all income levels"), and the demand (2)–(4) on p. 729. The computation above is this page's; the published text states the identity. The page reads "rises with income" as a positive derivative at $y$, and adds the global monotonicity of part 2, which follows. Read in the published version.
