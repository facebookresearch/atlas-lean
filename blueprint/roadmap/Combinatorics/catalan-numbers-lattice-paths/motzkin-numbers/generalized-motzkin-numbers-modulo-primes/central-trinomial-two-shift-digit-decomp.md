# Two-shift carry formula for central trinomial coefficients

For integers $a$ and $b$,
let $T_r$ be the generalized central trinomial coefficient with parameters $a,b$. Let $p>2$ be
prime and let $n$ be obtained by appending the base-$p$ digit $m\lt p-1$, then $k$ digits equal to
$p-1$, then $d\lt p$ to $q$. For integer coefficients $c_0,c_1,c_2$, set $s=p-d$ and
$C=\min(2,s-1)$. Let $H(s)$ be $c_1+b c_2$ if $s=1$, $c_2$ if $s=2$, and zero otherwise. Then

$$
\sum_{i=0}^2 c_i T_{n+i} \equiv
T_q \left(T_m T_{p-1}^k \sum_{i=0}^C c_i T_{d+i} + T_{m+1} H(s)\right) \pmod p.
$$

This is the symmetric, two-shift case of Kohen's Lemma 1 (pp. 9–10), with the carried factor
evaluated at digits $0$ and $1$.
