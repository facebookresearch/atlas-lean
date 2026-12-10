
# The ladder constructed from the top hiring probability

Fix parameters $r > 0$, $\sigma, \lambda_1 > 0$ with $\sigma + \lambda_1 \le 1$, $\lambda_0 \in (0, 1)$, a vacancy cost $C > 0$, an application cost $S > 0$, output $y$ and unemployment income $b$, and use the [urn-ball probabilities](urn-ball-hiring-and-employment-probabilities.md) $h$, $q$, $f$ and the maximal queue length $\bar a$. For an integer $M \ge 1$ and a top hiring probability $h_M \in (0, 1)$, the *constructed ladder* is defined from the top down:

- the top rung has $a_M = -\ln(1 - h_M)$, $q_M = h_M/a_M$, $w_M = y - (r + \sigma) C / h_M$, and $q_{M+1} = 0$;
- for $i = M, M - 1, \dots, 2$, once $a_M, \dots, a_i > 0$ are defined, with $q_k = q(a_k)$ and $f_k = f(a_k)$,

    $$w_{i-1} = w_M + \lambda_1 S - \frac{\lambda_1 q_i C}{f_i} - (r + \sigma) C \sum_{k=i}^{M} \frac{1}{f_k},$$

    $$h_{i-1} = \frac{(r + \sigma + \lambda_1 q_i)\, C}{y - w_{i-1}}, \qquad a_{i-1} = -\ln(1 - h_{i-1}), \qquad q_{i-1} = \frac{h_{i-1}}{a_{i-1}}.$$

The construction is *defined* at $(M, h_M)$ when $y - w_{i-1} > 0$ and $h_{i-1} < 1$ at every step. Its value of unemployment and its *equilibrium gap* are

$$J_u = \frac{1}{r} \Bigl( b - \lambda_0 S + \lambda_0 C\, \frac{q_1}{f_1} \Bigr),$$

$$\Delta(M, h_M) = \frac{w_M - b + \lambda_0 S}{r + \sigma} - \frac{C \lambda_0\, q_1}{(r + \sigma) f_1} - C \sum_{k=1}^{M} \frac{1}{f_k}.$$

A pair $(M, h_M)$ is an *equilibrium pair* if $1 - (1 + \bar a) e^{-\bar a} < h_M \le 1 - e^{-\bar a}$, the construction is defined at $(M, h_M)$, and $\Delta(M, h_M) = 0$.

## Depends on

- [Urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md)

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 4.3, the top-rung formulas before Proposition 1, the recursion (25)–(29), the gap (36), and condition (24) on $h_M$. The steps above are the source's (25)–(27) with $i = M - j$. With the values of employment of [the rung conditions](the-rung-conditions-determine-the-ladder-from-the-top.md), $\Delta(M, h_M) = J_e(w_1) - J_u - C/f_1$, the rung condition at the lowest rung; the source requires $\Delta = 0$ for the constructed sequence to be an equilibrium. The parameter range is the source's (Section 2): $r > 0$; separation probability $\sigma > 0$ and application probability $\lambda_1 < 1$ for an employed worker, two of the three mutually exclusive outcomes of the worker's shock, so $\sigma + \lambda_1 \le 1$; application probability $\lambda_0 < 1$ for an unemployed worker; and application cost $S > 0$.
