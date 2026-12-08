# Level Rook Zone Product eq level Product

Let $m > 0$ and let the Ferrers board have $n$ weakly increasing heights $b_i \le mn$.
Write $c_i = \lfloor b_i/m \rfloor$, $a_l = \#\{i < n : c_i \le l\}$, and
$r_l = \sum_{i\lt n,\,c_i=l} (b_i \bmod m)$. For each integer $x$ the zone product equals

$$
\prod_{0 \le l < n} \bigl(x - m(a_l - l - 1) + r_l\bigr).
$$
