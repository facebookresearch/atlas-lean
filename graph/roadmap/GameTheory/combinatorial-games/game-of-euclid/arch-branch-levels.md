# Levels of the branches of an arch

On numerator–denominator pairs write
$s(x, y) = (x, x + y)$ for the son and $t(x, y) = (x + y, y)$ for the daughter of a vertex of the
Calkin–Wilf tree. Let $a, b, c, d, k$ be natural numbers with $b < a$ and $c < d$. Then
$t(s^k(a - b, b))$, the daughter of the $k$-fold son of $(a - b, b)$, has first entry
$(k+1)a - kb$ and second entry $ka - (k-1)b$, and $s(t^k(c, d - c))$, the son of the $k$-fold
daughter of $(c, d - c)$, has first entry $kd - (k-1)c$ and second entry $(k+1)d - kc$, the
right-hand sides computed in the integers.

When $a/b$ and $c/d$ are the left and right tops of an arch, these pairs are level $k$ (level $0$
the top) of its left branch, which descends by nieces, and of its right branch, which descends by
nephews; the formulas hold without the arch-top hypothesis.

## Sources

- Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Lemma 5.1.

The source assumes $0 < b$ and $0 < c$; the cases $b = 0$ and $c = 0$ are derived here.
