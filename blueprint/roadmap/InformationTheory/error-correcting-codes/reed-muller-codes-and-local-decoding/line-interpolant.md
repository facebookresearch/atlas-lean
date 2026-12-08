# Line interpolant of a received word

The polynomial defined by
$h(T) = \sum_{i=0}^{d} w(x + \nu_i v) L_i(T)$, where
$L_i(T) = \prod_{j \ne i} (\nu_i - \nu_j)^{-1}(T - \nu_j)$ and the product runs over
$j \in \{0, \dots, d\} \setminus \{i\}$. Field inverses use the convention $0^{-1} = 0$,
so this formula is defined even when nodes repeat. Only when `ν` is injective is this
asserted to be the unique polynomial of degree at most `d` matching all queried values
`w (x + ν i • v)` at the nodes `ν i`.
