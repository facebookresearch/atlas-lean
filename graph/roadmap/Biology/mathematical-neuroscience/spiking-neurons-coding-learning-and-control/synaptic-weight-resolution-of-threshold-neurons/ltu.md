# Linear threshold unit

For real weights $w = (w_i)_{i < n}$ (`w : Fin n → ℝ`), a threshold
$\Theta \in \mathbb{R}$ and binary inputs $X = (X_i)_{i < n}$ (`X : Fin n → Bool`), `ltu w Θ X` is
true if and only if $\Theta \le \sum_i w_i X_i$, where $X_i$ counts as $1$ when true and $0$ when
false.

## Sources

- introduced here, for the linear threshold unit of R. D. Cazé, M. Stimberg, F1000Research 9 (2020) 1174, Definition 3 (version 3, the version read), which is stated there for weights and a threshold in given sets $\mathcal{W}$ and $\mathcal{T}$ of possible values, chosen from a finite set of numbers, and used there with "integer-valued and non-negative parameters" (Methods, after Definition 5).
