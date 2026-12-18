# Forward-only expected-count recursion for hidden Markov models

Let $h$ be a hidden
Markov model with a finite set of states, a start state Start, an end state End, transition
weights $T$ and emission weights $E$ in a commutative semiring, let $x_1, x_2, \dots$ be letters
and let $i, j$ be states. Then the forward values $f(X_k, m)$ and the path sums
$t_{i,j}(X_k, m)$ satisfy

$$f(X_0, m) = [m = \mathrm{Start}], \qquad t_{i,j}(X_0, m) = 0,$$



$$f(X_{k+1}, m) = \sum_{n} f(X_k, n)\, T_{n,m}\, E_m(x_{k+1}),$$



$$t_{i,j}(X_{k+1}, m) = \sum_{n} t_{i,j}(X_k, n)\, T_{n,m}\, E_m(x_{k+1}) +
  [m = j]\, f(X_k, i)\, T_{i,j}\, E_j(x_{k+1})$$

for all $k$ and $m$, and for every length $L$ the sequence $X = x_1 \cdots x_L$ has

$$P(X) = \sum_{n} f(X_L, n)\, T_{n,\mathrm{End}}, \qquad
  t_{i,j}(X) = \sum_{n} t_{i,j}(X_L, n)\, T_{n,\mathrm{End}} +
    [j = \mathrm{End}]\, f(X_L, i)\, T_{i,\mathrm{End}}.$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 1, Eqs. (3)–(4).
