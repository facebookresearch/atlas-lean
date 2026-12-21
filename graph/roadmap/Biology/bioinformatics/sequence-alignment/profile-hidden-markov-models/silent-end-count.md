# Silent End count

For a finite-state start/end HMM with decidable state equality, transition weights $T$ and
emission weights $E$ in a commutative semiring and letters $x_1, x_2, \dots$, if
$E_{\mathrm{End}}(a) = 0$ for every letter $a$, then for every state $i$ and length $L$ the count
of the finished $i \to \mathrm{End}$ transition sweep is $f(X_L, i)\, T_{i,\mathrm{End}}$, where
$f(X_L, i)$ is the forward value. Derived here from I. Miklós and I. M. Meyer, BMC
Bioinformatics 6 (2005) 231, Eq. (4), whose term $\sum_n t_{i,\mathrm{End}}(X_L, n)\,
T_{n,\mathrm{End}}$ vanishes when End emits nothing.
