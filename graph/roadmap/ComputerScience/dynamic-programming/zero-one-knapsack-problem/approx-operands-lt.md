# Operand widths of the FPTAS

Let $0 < \varepsilon$ and let $L$ be the length of
`encodeInput`. Then the following are below $2^L$: (1) every item weight and value (the contents
of the arrays read in every run, also when $M = 0$); (2) the capacity; (3) the numerator $a$ and
the denominator $b$; (4) the largest fitting value $M$; (5) the products $c = n b$ and $d = a M$;
(6) every rounding product $v_i c$ (each quotient $\lfloor v_i c / d \rfloor$ is at most its
product); (7) `ProfitDP.wordBound` of the rounded profits, which is at least $n + 1$ and so
bounds every loop counter of `loadItems`, `maxFit` and `roundAll`. `approx_run_width_lt`
derives the bounds for the run of `ProfitDP.solveCore` from (7).
