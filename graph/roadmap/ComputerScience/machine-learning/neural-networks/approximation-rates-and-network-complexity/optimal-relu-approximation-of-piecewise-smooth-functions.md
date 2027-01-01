# Optimal ReLU approximation of piecewise smooth functions

ReLU networks approximate piecewise smooth functions whose jumps lie on smooth hypersurfaces with an optimal number of quantized weights, at a depth fixed by the dimension and the smoothness.

**Theorem (Petersen–Voigtlaender).** Let $d \ge 2$, $r \in \mathbb{N}$ and $p, \beta, B > 0$, and write $\beta = n + \sigma$ with $n \in \mathbb{N}_0$ and $\sigma \in (0, 1]$. Let $\mathcal{F}_{\beta,d,B}$ be the set of $f \in C^n([-\tfrac12, \tfrac12]^d)$ with Hölder norm $\|f\|_{C^{0,\beta}} \le B$; this norm is the largest of the numbers $\|\partial^\alpha f\|_{\sup}$ with $|\alpha| \le n$ and of the $\sigma$-Hölder constants of the $\partial^\alpha f$ with $|\alpha| = n$. With $H = \mathbf{1}_{[0,\infty) \times \mathbb{R}^{d-1}}$, the horizon functions are $\mathcal{HF}_{\beta,d,B} = \{ f \circ T \}$ where $f(x) = H(x_1 + \gamma(x_2, \dots, x_d), x_2, \dots, x_d)$, $\gamma \in \mathcal{F}_{\beta,d-1,B}$ and $T$ is a coordinate permutation. Let $\mathcal{K}_{r,\beta,d,B}$ be the sets $K \subseteq [-\tfrac12, \tfrac12]^d$ such that for every $x$ in the cube some $f_x \in \mathcal{HF}_{\beta,d,B}$ agrees with $\mathbf{1}_K$ on the cube intersected with the $\ell^\infty$-ball of radius $2^{-r}$ around $x$. Put $\beta' = d\beta / (p(d-1))$ and $\beta_0 = \max\{\beta, \beta'\}$, and assume $\beta_0 > 2^{-4}$, so that $\lceil \log_2 \beta_0 \rceil \ge -3$ and the layer bound in item 1 is a positive number. Let

$$
\mathcal{E}^p_{r,\beta,d,B} = \bigl\{ \mathbf{1}_K \, g : g \in \mathcal{F}_{\beta',d,B}, \ K \in \mathcal{K}_{r,\beta,d,B} \bigr\}.
$$

A network has $(s, \varepsilon)$-quantized weights if all its weights and biases lie in $[-\varepsilon^{-s}, \varepsilon^{-s}] \cap 2^{-s \lceil \log_2(1/\varepsilon) \rceil} \mathbb{Z}$.

1. There are $c > 0$ and $s \in \mathbb{N}$ depending only on $d, p, \beta, r, B$ such that for every $\varepsilon \in (0, \tfrac12)$ and every $f \in \mathcal{E}^p_{r,\beta,d,B}$ there is a ReLU network $\Phi$ with at most $(4 + \lceil \log_2 \beta_0 \rceil)(12 + 3\beta_0/d)$ layers and at most $c \, \varepsilon^{-p(d-1)/\beta}$ nonzero, $(s, \varepsilon)$-quantized weights, whose realization $R(\Phi)$ satisfies $\|R(\Phi)\|_{\sup} \le \lceil B \rceil$ and

$$
\| f - R(\Phi) \|_{L^p([-\frac12, \frac12]^d)} \le \varepsilon .
$$

2. Conversely, let $C_0 > 0$. There are $C > 0$ and $\varepsilon_0 > 0$ such that for every encoding scheme of real numbers by bit strings and every activation $\varrho$ with $\varrho(0) = 0$, if $M$ is such that every $f \in \mathcal{HF}_{\beta,d,B}$ has a $\varrho$-network with at most $M$ nonzero weights, each encoded by at most $\lceil C_0 \log_2(1/\varepsilon) \rceil$ bits, and $L^p$ error at most $\varepsilon$, then for all $\varepsilon \in (0, \varepsilon_0)$

$$
M \ge C \, \frac{\varepsilon^{-p(d-1)/\beta}}{\log_2(1/\varepsilon)} .
$$

The exponent $p(d-1)/\beta$ depends on $p$; it equals $2(d-1)/\beta$ only for $p = 2$.

## Expansion

The construction approximates each smooth factor by local Taylor polynomials realized with deep ReLU multiplication networks, approximates the indicator of a horizon set by composing a smooth boundary approximant with a sharp ReLU step, glues the local horizon pieces of a set in $\mathcal{K}_{r,\beta,d,B}$ with a partition of the cube into $2^{rd}$ boxes, and multiplies the two factors; the $L^p$ error of the step near the jump surface gives the exponent $p(d-1)/\beta$. The lower bound counts the functions representable with quantized weights and compares with the metric entropy of horizon classes in $L^p$. Pages needed: ReLU approximation of the indicator of a half-space and of smooth boundary functions, the multiplication network, the entropy count of quantized networks, and the metric entropy of horizon classes.

## Depends on

- [Deep ReLU approximation of squaring and multiplication](../universal-approximation-and-barron-theory/relu-squaring-and-multiplication-approximation.md)

## Proof depends on

- [Deep ReLU approximation of squaring and multiplication](../universal-approximation-and-barron-theory/relu-squaring-and-multiplication-approximation.md)

## Sources

- P. Petersen and F. Voigtlaender, *Optimal approximation of piecewise smooth functions using deep ReLU neural networks*, Neural Networks 108, 296-330, 2018, Section 3.1 (the norm), Definitions 2.9 and 3.3, Corollary 3.7 and Theorem 4.2, with numbering as in arXiv:1709.05289v4. <https://doi.org/10.1016/j.neunet.2018.08.019>
