# Kimball prudence and the precautionary premium

Kimball showed that precautionary saving is governed by absolute prudence exactly as risk premia are governed by absolute risk aversion, by applying Pratt's theory to marginal utility.

**Setting.** Let $I$ be an open interval and $u_1, u_2 \colon I \to \mathbb{R}$ three times continuously differentiable with $u_k'' < 0$ on $I$. The absolute prudence of $u_k$ is $\eta_k(x) = -u_k'''(x)/u_k''(x)$. For $w \in I$ and a random variable $\varepsilon$ with $\mathbb{E}\varepsilon = 0$ and $w + \varepsilon$ supported in a compact subinterval of $I$, the precautionary premium $\psi_k(w,\varepsilon)$ is the unique number with

$$
u_k'\bigl(w - \psi_k(w,\varepsilon)\bigr) = \mathbb{E}\,u_k'(w + \varepsilon).
$$

**Theorem (Kimball 1990).** The following are equivalent: (i) $\eta_2(x) \ge \eta_1(x)$ for every $x \in I$; (ii) $\psi_2(w,\varepsilon) \ge \psi_1(w,\varepsilon)$ for every such $w$ and $\varepsilon$; (iii) $-u_2' = \phi \circ (-u_1')$ for some increasing concave $\phi$. Moreover $\psi_k(w,\varepsilon) > 0$ for every nondegenerate $\varepsilon$ whenever $u_k''' > 0$ on $I$; weak positivity of the premium for all such risks is equivalent to convexity of $u_k'$ on $I$.

**Remarks.** The premium is well defined because $u_k'$ is continuous and strictly decreasing, and $\mathbb{E}\,u_k'(w+\varepsilon)$ lies between the extreme values of $u_k'$ on the range of $w + \varepsilon$. The function $v_k = -u_k'$ is increasing, and $\eta_k$ is its Arrow–Pratt coefficient.

## Depends on

None.

## Proof depends on

- [Arrow–Pratt coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md)

## Sources

- [Kimball, M. S. (1990). Precautionary saving in the small and in the large. Econometrica 58, 53.](https://doi.org/10.2307/2938334)
