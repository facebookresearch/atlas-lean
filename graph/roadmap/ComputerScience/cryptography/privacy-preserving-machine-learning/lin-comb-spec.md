# Linear combinations of replicated sharings are computed locally

Let $R$ be a commutative
ring and let $a, b, c \in R$. For triples of shares $x$ and $y$, let $w$ be the triple with
$w_j = a x_j + b y_j$, plus $c$ for $j = 0$. Then
$w_0 + w_1 + w_2 = a(x_0 + x_1 + x_2) + b(y_0 + y_1 + y_2) + c$, and there is a map $g$ such
that $(w_i, w_{i+1}) = g(i, (x_i, x_{i+1}), (y_i, y_{i+1}))$ for all $x$, $y$ and every party $i$,
indices modulo $3$.

## Sources

- Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2 (linear operations), p. 193, which states it for shares modulo $m$.
