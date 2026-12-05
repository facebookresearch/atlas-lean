# Forward recursion for emission-count path sums

For a hidden Markov model with a finite
set of states, transition weights $T$ and emission weights $E$ in a commutative semiring,
letters $x_1, x_2, \dots$, states $i, m$, a letter $y$ and $k \in \mathbb{N}$,

$$e_i(y, X_{k+1}, m) = \sum_{n} e_i(y, X_k, n)\, T_{n,m}\, E_m(x_{k+1}) +
  [m = i \wedge x_{k+1} = y]\, f(X_{k+1}, i).$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 2, the recursion, here with the added term written as the forward value $f(X_{k+1}, i)$.
