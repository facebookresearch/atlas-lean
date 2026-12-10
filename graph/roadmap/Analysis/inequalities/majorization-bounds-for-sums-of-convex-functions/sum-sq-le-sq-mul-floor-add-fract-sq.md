# Greedy bound on a finite sum of squares

Let $c > 0$, let $s$ be a finite set and let
$x_i \in [0, c]$ for $i \in s$, with sum $t = \sum_{i \in s} x_i$. Then

$$\sum_{i \in s} x_i^2 \le c^2 \big(\lfloor t/c \rfloor + \{t/c\}^2\big),$$

where $\{y\} = y - \lfloor y \rfloor$ is the fractional part.

## Sources

- derived here: it is the bound `ConvexOn.sum_le_mul_add_of_sum_eq` for the convex function $x \mapsto x^2$ on $[0, c]$, with $t = \lfloor t/c \rfloor c + c\{t/c\}$.
