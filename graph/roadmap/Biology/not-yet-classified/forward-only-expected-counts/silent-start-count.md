# Silent Start count

For a finite-state start/end HMM with decidable state equality, transition weights $T$ and
emission weights $E$ in a commutative semiring and letters $x_1, x_2, \dots$, if
$E_{\mathrm{Start}}(a) = 0$ for every letter $a$, then for every state $j$ and every
$L \in \mathbb{N}$ the count of the finished $\mathrm{Start} \to j$ transition sweep on
$x_1 \cdots x_{L+1}$ is $T_{\mathrm{Start},j}\, E_j(x_1)\, b_{L+1}(1, j)$, where $b_{L+1}$ is the
backward weight. Derived here from I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231,
Theorem 1 (Eqs. (3)–(4)); the sum in their Eq. (1), which starts at $k = 1$, has no such
term.
