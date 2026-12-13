# Reproduction number and Lipschitz stability conditions for a delayed SIR model with vaccination and treatment

**Model.** Let $x, y, z$ be susceptible, infected and recovered numbers, with delays $\eta$ (vaccination), $\tau$ (infection) and $\delta$ (treatment):

$$\begin{aligned}
x' &= a - b f(x,y) - dx - c\,v(x(t-\eta)) + \alpha z,\\
y' &= b_1 f(x(t-\tau), y) - r\,p(y) - d_1 y,\\
z' &= r\,p(y(t-\delta)) - \alpha z,
\end{aligned}$$

with $a, b, b_1, d, c, \alpha, r, d_1 > 0$ and delays $\eta, \tau, \delta \ge 0$. For nonnegative arguments, the incidence $f$, vaccination $v$ and treatment $p$ are nonnegative and $C^1$ (including at the boundary), $f(0,y) = f(x,0) = 0$, $v(0) = p(0) = 0$, $f$ is nondecreasing in each argument, $v$ and $p$ are nondecreasing, and, with positive constants $K_3, K_4, M_1, M_2, L_1, L_2$, they satisfy the Lipschitz bounds

$$|f(x,y) - f(\bar x,\bar y)| \le K_3|x-\bar x| + K_4|y-\bar y|,$$

$$M_1|x-\bar x| \le |v(x) - v(\bar x)| \le M_2|x-\bar x|, \qquad L_1|y-\bar y| \le |p(y) - p(\bar y)| \le L_2|y-\bar y|.$$

**Reproduction number.** There is $x^* > 0$ with $a = dx^* + c\,v(x^*)$, and $(x^*, 0, 0)$ is a constant solution of the system. Let $f_y(x^*, 0)$ and $p'(0)$ be the one-sided derivatives from the right at $0$. The infection and removal matrices are $F = (b_1 f_y(x^*, 0))$ and $V = (r\,p'(0) + d_1)$, the next-generation matrix is $F V^{-1} = \big(b_1 f_y(x^*, 0)/(r\,p'(0) + d_1)\big)$, and

$$R_0 = \frac{b_1 f_y(x^*, 0)}{r\,p'(0) + d_1}.$$

## Remarks

**The source's version.** Theorem 3.4 prints that for $R_0<1$ the system is locally stable under the condition $\dfrac{r}{\alpha}e^{-\lambda \delta}\dfrac{dp(0)}{d y_\delta}< 1$. As printed, it fails: see the Expansion.

**The source's version.** Theorem 4.1 (preprint numbering; Theorem 5 of the published article) states that, with no time lags, the endemic equilibrium is globally asymptotically stable when $f$, $v$ and $p$ are Lipschitz in the required sense and $b K_1 -b_1 K_3 +d+c M_ 1>0$ and $b K_2-b_1 K_4+ r L_1+r L_2+d_1 >0$ hold, where $K_1, K_2$ are lower Lipschitz constants of $f$. As printed, it fails: see the Expansion.

## Expansion

Statement prerequisites:

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- Sushil Pathak and Venkata Ratnam Kota, "An influential study of a time-delayed epidemic model incorporating vaccination and treatment interventions", *Advances in Continuous and Discrete Models* 2025 (2025), 57, <https://doi.org/10.1186/s13662-025-03920-0>. Preprint version: arXiv:2307.00339 (2023), Section 2 (system (2), conditions (3)), Section 3.3 ($R_0$), Theorem 3.4 and Theorem 4.1, <https://doi.org/10.48550/arXiv.2307.00339>.
