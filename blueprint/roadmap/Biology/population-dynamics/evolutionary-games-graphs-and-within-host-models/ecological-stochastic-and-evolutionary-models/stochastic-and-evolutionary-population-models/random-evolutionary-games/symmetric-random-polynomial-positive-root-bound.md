# Symmetric random polynomial positive-root bound

This page concerns random polynomials whose deterministic coefficient weights are palindromic and whose variance polynomial has only real roots. It asks how few positive roots such a polynomial can have on average.

**Setting.** Fix a degree $m$ and real deterministic weights $a_0,\dots,a_m$. Let $\xi_0,\dots,\xi_m$ be i.i.d. standard random variables, and consider the random polynomial $\sum_{i=0}^m a_i\xi_i x^i$. The weights are *symmetric* when $a_i = a_{m-i}$ for all $i$. The polynomial $\sum a_i^2 x^i$ is *real-rooted* when all its $m$ roots are real.

**Theorem.** For random polynomials $\sum_{i=0}^m a_i\xi_i x^i$ with symmetric coefficients $a_i = a_{m-i}$ and $\sum a_i^2 x^i$ real-rooted, the expected number of positive roots is at least $\sqrt m/2$, with equality for $a_i = \sqrt{\binom mi}$.

## Sources

- Manh Hong Duong and The Anh Han, "Random evolutionary games and random polynomials", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 481 (2025), 20240911, <https://doi.org/10.1098/rspa.2024.0911>; numbering as in arXiv:2304.13831: Theorem 4.1 (Section 4).
