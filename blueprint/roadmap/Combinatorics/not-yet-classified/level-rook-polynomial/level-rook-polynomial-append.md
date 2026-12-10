# Level Rook Polynomial append

Let $m > 0$ and let $B$ have $n$ columns, each of height at most $h$.
Write $P_B(x)$ for the $m$-level rook polynomial at the integer $x$ and $Q_B(x)$ for the
contribution from placements occupying level $\lfloor h/m \rfloor$. Appending a column of
height $h$ gives

$$
P_{B+h}(x) = (x + h - mn) P_B(x) + (m - h \bmod m) Q_B(x).
$$
