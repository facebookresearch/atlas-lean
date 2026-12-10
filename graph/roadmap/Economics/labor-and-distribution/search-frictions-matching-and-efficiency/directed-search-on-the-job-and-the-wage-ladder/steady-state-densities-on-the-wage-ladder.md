
# Steady-state densities on the wage ladder

With the [urn-ball probabilities](urn-ball-hiring-and-employment-probabilities.md) $h$ and $q$, let $M \ge 2$, $\sigma, \lambda_1 > 0$ with $\sigma + \lambda_1 \le 1$, $\lambda_0 \in (0, 1)$ and $k > 0$, and let $a_1, \dots, a_M > 0$ be the queue lengths on the rungs of a wage ladder, with $h_i = h(a_i)$, $q_i = q(a_i)$ and $q_{M+1} = 0$. Let the unemployment rate $u > 0$ and the masses $n_1, \dots, n_M > 0$ of workers on the rungs satisfy the steady-state flow equations

$$(\sigma + \lambda_1 q_{i+1})\, n_i = \lambda_1 n_{i-1} q_i \quad (2 \le i \le M), \qquad (\sigma + \lambda_1 q_2)\, n_1 = \lambda_0 u\, q_1,$$

and let the vacancy shares on the rungs be

$$v_1 = \frac{\lambda_0 u}{a_1 k}, \qquad v_i = \frac{\lambda_1 n_{i-1}}{a_i k} \quad (2 \le i \le M).$$

Then:

1. $n_{i-1}/n_i = (\sigma/\lambda_1 + q_{i+1})/q_i$ for $2 \le i \le M$;
2. for $2 \le i \le M$,

    $$\frac{v_{i-1}}{v_i} = \frac{\sigma a_i/\lambda_1 + h_i}{h_{i-1}},$$

    so if the hiring probabilities increase along the ladder, $h_1 < h_2 < \dots < h_M$, the density of offer wages is strictly decreasing: $v_1 > v_2 > \dots > v_M$;

3. the density of employed wages decreases at the top rung, $n_{M-1} > n_M$, exactly when $\sigma/\lambda_1 > q_M$. In particular, with $\bar a$ the maximal queue length, if $a_M \ge \bar a - \ln(1 + \bar a)$ and

    $$\frac{\sigma}{\lambda_1} > \frac{1 - (1 + \bar a) e^{-\bar a}}{\bar a - \ln(1 + \bar a)},$$

    then $n_{M-1} > n_M$; and if $a_M \le \bar a$ and $\sigma/\lambda_1 < q(\bar a)$, then $n_{M-1} < n_M$.

## Depends on

- [Urn-ball hiring and employment probabilities](urn-ball-hiring-and-employment-probabilities.md)

## Proof depends on

- [Properties of the urn-ball probabilities](properties-of-the-urn-ball-probabilities.md): $h = a q$, and $q$ is strictly decreasing.

*Part 1.* Divide the flow equation for rung $i$ by $\lambda_1 n_i q_i > 0$. *Part 2.* For $i \ge 3$, part 1 at rung $i - 1$ and $q a = h$ give

$$\frac{v_{i-1}}{v_i} = \frac{n_{i-2}}{n_{i-1}} \cdot \frac{a_i}{a_{i-1}} = \frac{(\sigma/\lambda_1 + q_i)\, a_i}{q_{i-1} a_{i-1}} = \frac{\sigma a_i/\lambda_1 + h_i}{h_{i-1}}.$$

For $i = 2$, the flow equation for rung $1$ gives $\lambda_0 u = (\sigma + \lambda_1 q_2) n_1 / q_1$, and the same computation applies. Since $\sigma a_i/\lambda_1 > 0$, the ratio exceeds $h_i/h_{i-1}$, which is greater than $1$ when $h_{i-1} < h_i$. *Part 3.* With $q_{M+1} = 0$, part 1 gives $n_{M-1}/n_M = (\sigma/\lambda_1)/q_M$. The number $\bar a - \ln(1 + \bar a)$ is positive, and since $e^{-(\bar a - \ln(1 + \bar a))} = (1 + \bar a) e^{-\bar a}$, the right-hand side of the displayed condition is $q(\bar a - \ln(1 + \bar a))$. Because $q$ is strictly decreasing, $a_M \ge \bar a - \ln(1 + \bar a)$ gives $q_M \le q(\bar a - \ln(1 + \bar a)) < \sigma/\lambda_1$, and $a_M \le \bar a$ gives $q_M \ge q(\bar a) > \sigma/\lambda_1$.

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Section 4.3, the flow equations (38) and the vacancy shares (14); Section 6.1, Proposition 6 with condition (48), and its proof in Appendix F. The source derives the increasing hiring probabilities from its Proposition 2 and the bounds on $a_M$ from (24); this page takes them as hypotheses. The source's numerical sufficient condition for small $r$ is not stated here.
