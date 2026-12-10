# Minimum weight for an exact profit

`minWeight pr items k p` follows the recurrence
$A(0, 0) = 0$, $A(0, p) = \bot$ for $p > 0$ and $A(k + 1, \cdot) =$ `relax` of item $k$
applied to $A(k, \cdot)$. For $k \le n$, by `minWeight_sound` and `minWeight_complete`, it is
the least total weight of a set of indices below $k$ with total profit exactly $p$, or `none` when
there is no such set. (For $k > n$ the recurrence reads past the end of the list, where the
items have weight $0$.)
