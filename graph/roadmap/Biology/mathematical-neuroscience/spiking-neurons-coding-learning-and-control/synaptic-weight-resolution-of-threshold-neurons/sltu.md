# Sub-linear threshold unit

For binary weights $w_{k,j}$ of $d$ dendrites $k < d$ on $n$
inputs $j < n$ (`w : Fin d → Fin n → Bool`), a threshold $\Theta \in \mathbb{R}$ and binary inputs
$X = (X_j)_{j < n}$ (`X : Fin n → Bool`), `sltu w Θ X` is true if and only if
$\Theta \le \sum_k \min\bigl(\sum_j w_{k,j} X_j, 1\bigr)$, where $w_{k,j}$ and $X_j$ count as $1$
when true and $0$ when false.

## Sources

- introduced here, for the sub-linear threshold unit of R. D. Cazé, M. Stimberg, F1000Research 9 (2020) 1174, Definition 5 (version 3, the version read), which is stated there for binary weights and a threshold in a given set $\mathcal{T}$ of possible values.
