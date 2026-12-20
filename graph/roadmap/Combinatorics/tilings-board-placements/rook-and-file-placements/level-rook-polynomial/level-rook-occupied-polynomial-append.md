# Level Rook Occupied Polynomial append

Let $m > 0$ and let $B$ have $n$ columns, each of height at most $h$. Write
$q = \lfloor h/m \rfloor$ and $r = h \bmod m$. Let $P_B(x)$ be the $m$-level rook polynomial
at the integer $x$ and $Q_B(x)$ its contribution from placements occupying level $q$.
After appending a column of height $h$, the contribution from placements occupying level $q$ is

$$
Q_{B+h}(x) = r P_B(x) + (x + mq - mn + m - r) Q_B(x).
$$
