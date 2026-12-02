# The export productivity threshold in Chaney's model

In [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md), fix one differentiated sector and drop its index: $\mu = \mu_h$, $\sigma = \sigma_h$, $\tau_{ij} = \tau^h_{ij}$, $f_{ij} = f^h_{ij}$. Take a destination $j$ with income $Y_j > 0$ and sector price index $P_j > 0$ as given. A firm of country $i$ with productivity $\varphi > 0$ that charges $p$ in $j$ sells $q = \mu Y_j P_j^{\sigma-1}p^{-\sigma}$ units there, worth $pq = \mu Y_j (p/P_j)^{1-\sigma}$, at unit cost $c = w_i\tau_{ij}/\varphi$.

**Theorem.**

1. The operating profit $(p - c)q$ is maximized exactly at the price $p_{ij}(\varphi) = \frac{\sigma}{\sigma-1}\frac{w_i\tau_{ij}}{\varphi}$, and then the firm's sales in $j$ are $x_{ij}(\varphi) = \mu Y_j\bigl(p_{ij}(\varphi)/P_j\bigr)^{1-\sigma}$ and its profit from serving $j$ is

    $$\pi_{ij}(\varphi) = \frac{x_{ij}(\varphi)}{\sigma} - f_{ij} = \frac{\mu}{\sigma}Y_j\Bigl[\frac{\sigma}{\sigma-1}\frac{w_i\tau_{ij}}{\varphi P_j}\Bigr]^{1-\sigma} - f_{ij}.$$

2. $\pi_{ij}$ is continuous and strictly increasing on $(0, \infty)$, tends to $-f_{ij} < 0$ as $\varphi \to 0$ and to $+\infty$ as $\varphi \to \infty$, and vanishes exactly at

    $$\bar\varphi_{ij} = \lambda_1\Bigl(\frac{f_{ij}}{Y_j}\Bigr)^{1/(\sigma-1)}\frac{w_i\tau_{ij}}{P_j}, \qquad \lambda_1 = \Bigl(\frac{\sigma}{\mu}\Bigr)^{1/(\sigma-1)}\frac{\sigma}{\sigma-1}.$$

    So serving $j$ is profitable exactly for $\varphi > \bar\varphi_{ij}$, and $x_{ij}(\bar\varphi_{ij}) = \sigma f_{ij}$.

**Proof.** (1) With $K = \mu Y_jP_j^{\sigma-1} > 0$, the operating profit is $g(p) = K(p - c)p^{-\sigma}$ for $p > 0$, with $g'(p) = Kp^{-\sigma-1}\bigl[(1 - \sigma)p + \sigma c\bigr]$. Since $\sigma > 1$, $g' > 0$ for $p < \sigma c/(\sigma - 1)$ and $g' < 0$ after it, so $p = \sigma c/(\sigma-1)$ is the unique maximizer. At this price $p - c = p/\sigma$, so the operating profit is $pq/\sigma = x_{ij}(\varphi)/\sigma$, and subtracting the fixed cost gives the displayed formula.

(2) The bracket is a positive constant times $\varphi^{-1}$, so $\pi_{ij}(\varphi) = A\varphi^{\sigma-1} - f_{ij}$ with

$$A = \frac{\mu}{\sigma}Y_j\bigl[\frac{\sigma}{\sigma-1}\frac{w_i\tau_{ij}}{P_j}\bigr]^{1-\sigma} > 0;$$

since $\sigma - 1 > 0$ this is continuous, strictly increasing, tends to $-f_{ij}$ at $0$ and to $+\infty$ at $\infty$. Solving $A\varphi^{\sigma-1} = f_{ij}$ gives

$$\varphi^{\sigma-1} = \frac{\sigma f_{ij}}{\mu Y_j}\bigl[\frac{\sigma}{\sigma-1}\frac{w_i\tau_{ij}}{P_j}\bigr]^{\sigma-1},$$

that is

$$\varphi = (\sigma/\mu)^{1/(\sigma-1)}(f_{ij}/Y_j)^{1/(\sigma-1)}\frac{\sigma}{\sigma-1}\frac{w_i\tau_{ij}}{P_j} = \bar\varphi_{ij}.$$

Finally $\pi_{ij}(\bar\varphi_{ij}) = 0$ means $x_{ij}(\bar\varphi_{ij})/\sigma = f_{ij}$.

## Depends on

- [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International Trade", *American Economic Review* 98(4):1707–1721, 2008, <https://doi.org/10.1257/aer.98.4.1707>: Section I, the firm-level exports (4), and Section II, "Productivity Threshold", the profit function and the threshold (7) with $\lambda_1$ from footnote 8. The source states the profit and the threshold; the page derives the mark-up price and solves for the threshold. (Read in the published version.)
