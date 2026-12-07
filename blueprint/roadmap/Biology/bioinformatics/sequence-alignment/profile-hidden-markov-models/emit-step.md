# One step of the emission-count sweep

For a hidden Markov model with a finite set of
states, transition weights $T$ and emission weights $E$ in a commutative semiring, a state $i$,
letters $y, a$ and a pair $(f, e)$ of functions on the states, the next pair is

$$f'(m) = \sum_{n} f(n)\, T_{n,m}\, E_m(a), \qquad
  e'(m) = \sum_{n} e(n)\, T_{n,m}\, E_m(a) + [m = i \wedge a = y]\, f'(i).$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 2, the recursion, with the added term written as $f'(i)$.
