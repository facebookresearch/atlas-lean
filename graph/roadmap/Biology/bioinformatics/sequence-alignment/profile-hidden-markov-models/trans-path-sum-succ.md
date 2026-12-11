# Forward recursion for transition-count path sums

For a hidden Markov model with a finite
set of states, transition weights $T$ and emission weights $E$ in a commutative semiring,
letters $x_1, x_2, \dots$, states $i, j, m$ and $k \in \mathbb{N}$,

$$t_{i,j}(X_{k+1}, m) = \sum_{n} t_{i,j}(X_k, n)\, T_{n,m}\, E_m(x_{k+1}) +
  [m = j]\, f(X_k, i)\, T_{i,j}\, E_j(x_{k+1}).$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 1, Eq. (3), and its proof, Eqs. (5)–(6).
