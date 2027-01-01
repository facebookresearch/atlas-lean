# Fixed-point lower bound for the exponential

A natural number $u$ stands for the real number $u / 2^{30}$. The function $\mathrm{expLb}$ maps a natural number $a$ to a natural number computed with natural-number arithmetic only: it halves $a$, rounding down, until it is at most $2^{29}$ (one half) or eight halvings are done, evaluates, at the scaled value $y$ of the halved number, the polynomial $1 + y + y^2/2 + y^3/6 + y^4/24$ with every operation rounded down, and squares the result, rounded down, once per halving.

For every real number $x$ and natural number $a$ with $a / 2^{30} \le x$,

$$\mathrm{expLb}(a) / 2^{30} \le e^x.$$
