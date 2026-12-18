# One step of the transition-count sweep

For a hidden Markov model with a finite set of
states, transition weights $T$ and emission weights $E$ in a commutative semiring, states $i, j$,
a letter $a$ and a pair $(f, t)$ of functions on the states, the next pair is

$$f'(m) = \sum_{n} f(n)\, T_{n,m}\, E_m(a), \qquad
  t'(m) = \sum_{n} t(n)\, T_{n,m}\, E_m(a) + [m = j]\, f(i)\, T_{i,j}\, E_j(a).$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 1, the recursion Eq. (3).
