# A cell of row $k + 1$

Read $A(k, p)$, compare $p_k$ with $p$, and if $p_k \le p$ read
$A(k, p - p_k)$, add $w_k$ unless it is the sentinel, and take the minimum.
