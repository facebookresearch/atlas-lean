# Relative position from matching occurrence counts

Let $w = \ell_0 \ell_1 \ell_2 \cdots$
be an infinite word over $\{a, b\}$, with `true` encoding $a$ and `false` encoding $b$. Let
$k \ge 0$ and suppose $\ell_i = a$ and $\ell_j = b$, with exactly $k$ occurrences of $a$ before
position $i$ and exactly $k$ occurrences of $b$ before position $j$. Then the relative position
function $r(n) = p_b(n) - p_a(n)$ satisfies $r(k + 1) = j - i$.
