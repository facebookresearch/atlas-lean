# Fixed-point upper bound for (exp x − 1)/x

A natural number $u$ stands for the real number $u / 2^{30}$. The function $\mathrm{expm1DivUb}$ maps a natural number $a$ to a natural number computed with natural-number arithmetic only: $2^{30}$ for $a = 0$; for $0 < a \le 2^{30}$, the polynomial $1 + a/2 + a^2/6 + a^3/24 + a^4/100$ in the scaled value of $a$ with every operation rounded up; and for $a > 2^{30}$, the scaled quotient $2^{30} (\mathrm{expUb}(a) - 2^{30}) / a$ rounded up, where $\mathrm{expUb}$ is the [fixed-point upper bound for the exponential](exp-le-to-real-exp-ub.md).

For every real number $x$ and natural number $a$ with $0 \le x \le a / 2^{30} \le 256$,

$$q(x) \le \mathrm{expm1DivUb}(a) / 2^{30}, \qquad \text{where } q(0) = 1 \text{ and } q(x) = \frac{e^x - 1}{x} \text{ for } x \ne 0.$$
