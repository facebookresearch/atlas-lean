
# The rung conditions determine the ladder from the top

Let $M \ge 1$ and let $r > 0$, $\sigma, \lambda_1 > 0$ with $\sigma + \lambda_1 \le 1$, $\lambda_0 \in (0, 1)$, a vacancy cost $C > 0$, an application cost $S > 0$, output $y$ and unemployment income $b$. With the [urn-ball probabilities](urn-ball-hiring-and-employment-probabilities.md) $h$, $q$ and $f$, consider wages $w_1, \dots, w_M$, queue lengths $a_1, \dots, a_M > 0$ with $h_i = h(a_i)$, $q_i = q(a_i)$, $f_i = f(a_i)$, and $q_{M+1} = 0$, values of employment $J_1, \dots, J_M$, and a value of unemployment $J_0 = J_u$. Suppose that, for $i = 1, \dots, M$,

- (free entry) $\dfrac{C}{h_i} = \dfrac{y - w_i}{r + \sigma + \lambda_1 q_{i+1}}$;
- (values of employment) for $i < M$,

    $$J_i = \frac{w_i + \sigma J_u - \lambda_1 S + \lambda_1 q_{i+1} J_{i+1}}{r + \sigma + \lambda_1 q_{i+1}}, \qquad J_M = \frac{w_M + \sigma J_u}{r + \sigma};$$

- (rung condition) $J_i - J_{i-1} = C/f_i$;

and that $r J_u = b - \lambda_0 S + \lambda_0 q_1 (J_1 - J_u)$. Then, for $j = 0, 1, \dots, M - 1$,

$$h_{M-j} = \frac{(r + \sigma + \lambda_1 q_{M-j+1})\, C}{y - w_{M-j}}, \qquad a_{M-j} = -\ln(1 - h_{M-j}), \qquad q_{M-j} = \frac{h_{M-j}}{a_{M-j}},$$

and, for $j = 0, 1, \dots, M - 2$,

$$w_{M-j-1} = w_M + \lambda_1 S - \frac{\lambda_1 q_{M-j} C}{f_{M-j}} - (r + \sigma)\, C \sum_{t=0}^{j} \frac{1}{f_{M-t}},$$

$$J_{M-j-1} = \frac{\sigma J_u + w_M}{r + \sigma} - C \sum_{t=0}^{j} \frac{1}{f_{M-t}},$$

and

$$J_u = \frac{1}{r} \Bigl( b - \lambda_0 S + \lambda_0 C\, \frac{q_1}{f_1} \Bigr).$$

So the whole ladder is determined recursively by its top rung.

## Depends on

- [Urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md)

## Proof depends on

The proof is algebra on the hypotheses; it cites no outside theorem. *The first three formulas.* Free entry rearranges to the formula for $h_{M-j}$, whose denominator $y - w_{M-j}$ is positive because $C/h_i > 0$. Since $h(a) = 1 - e^{-a}$, $a_{M-j} = -\ln(1 - h_{M-j})$, and $q = h/a$ by definition. *Values of employment.* Summing the rung conditions from $i = M - j$ to $M$ gives $J_{M-j-1} = J_M - C \sum_{t=0}^{j} 1/f_{M-t}$, and $J_M = (w_M + \sigma J_u)/(r + \sigma)$. *Wages.* For $i = M - j \ge 2$, solve the value equation of rung $i - 1$ for its wage:

$$w_{i-1} = (r + \sigma) J_{i-1} - \sigma J_u + \lambda_1 S - \lambda_1 q_i \bigl(J_i - J_{i-1}\bigr),$$

substitute the rung condition $J_i - J_{i-1} = C/f_i$ and the formula for $J_{i-1}$ just found; the terms $\pm \sigma J_u$ cancel. *Unemployment.* The rung condition at $i = 1$ gives $J_1 - J_u = C/f_1$, so $r J_u = b - \lambda_0 S + \lambda_0 C q_1/f_1$.

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 4, equations (15)–(19) for the rung conditions and (25)–(29) for the recursion, Proposition 1, and its proof in Appendix B. The source derives the hypotheses here as necessary conditions of an equilibrium ladder (Sections 4.1–4.2); this page takes them as hypotheses, in the source's parameter range (Section 2: $r > 0$, $S > 0$, probabilities $\sigma > 0$ and $\lambda_1 < 1$ of two of the three mutually exclusive outcomes of an employed worker's shock, so $\sigma + \lambda_1 \le 1$, and $\lambda_0 < 1$), and proves the recursion. The source writes the worker values with the application cost paid on every rung below the top and none at the top, which this page states explicitly.
