# Fixed-point upper bound for the exponential

A natural number $u$ stands for the real number $u / 2^{30}$. The function $\mathrm{expUb}$ maps a natural number $a$ to a natural number computed with natural-number arithmetic only: it halves $a$, rounding up, until it is at most $2^{28}$ (one quarter) or eight halvings are done, evaluates, at the scaled value $y$ of the halved number, the polynomial $1 + y + y^2/2 + y^3/6 + y^4/24 + y^5/100$ with every operation rounded up, and squares the result, rounded up, once per halving.

For every real number $x$ and natural number $a$ with $0 \le x \le a / 2^{30}$ and $x \le 256$,

$$e^x \le \mathrm{expUb}(a) / 2^{30}.$$
