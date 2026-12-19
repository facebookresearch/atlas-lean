# Folding a foldable encoding computes a multilinear evaluation

Let $\mathbb F$ be any field and let $C$ be a [foldable linear code](foldable-linear-code.md) of depth $d$, with generator matrices $G_0, \dots, G_d$ and the two scale vectors $T_i, T'_i$ at each level ($T_i - T'_i$ has no zero entry); write $\mathrm{Enc}_i(\mathbf m) = \mathbf m\,G_i$ for the level-$i$ [encoding](../../../../InformationTheory/error-correcting-codes/linear-codes/encode.md). Split a word or a message of level $i+1$ into its two contiguous halves ([half index](half-index.md)). For a challenge $r \in \mathbb F$, the [folded word](fold-word.md) $f' = \mathrm{fold}_i(r, f)$ of a level-$(i+1)$ word $f$ has, at position $j$, the value at $r$ of the affine function through $(t_j, f_j)$ and $(t'_j, f_{j+n})$, where $f_j, f_{j+n}$ are the two corresponding coordinates of the halves and $t_j \ne t'_j$ the two scales:

$$f'_j = f_j + \frac{f_j - f_{j+n}}{t_j - t'_j}\,(r - t_j).$$

1. (Fold step) For every level $i < d$, message $\mathbf m = (m_0, m_1)$ of level $i+1$ (split into halves) and $r \in \mathbb F$, $\mathrm{fold}_i\big(r, \mathrm{Enc}_{i+1}(\mathbf m)\big) = \mathrm{Enc}_i(m_0 + r\,m_1)$.
2. (Terminal evaluation) Let $k_0 = 1$, and view $\mathbf m \in \mathbb F^{2^d}$ as the coefficient vector of the [multilinear polynomial](coefficient-polynomial.md) $\bar m$ in $d$ variables, the coefficient of the squarefree monomial with support $a$ being the entry at the [index](coefficient-index.md) of $a$ in the recursive split order. If words $w_d = \mathrm{Enc}_d(\mathbf m)$ and $w_i = \mathrm{fold}_i(r_{d-i}, w_{i+1})$ for $i = d-1, \dots, 0$ are obtained by folding with challenges $r_1, \dots, r_d$, then $w_0 = \mathrm{Enc}_0\big(\bar m(r_d, \dots, r_1)\big)$, and for every $s \in \mathbb F$, $w_0 = \mathrm{Enc}_0(s)$ exactly when $s = \bar m(r_d, \dots, r_1)$.
3. (Coefficients and Boolean interpolation) For every $x \in \mathbb F^d$, $\bar m(x) = \sum_{a \in \{0,1\}^d} m_{a}\,\widetilde{\chi}_a(x)$, where $\widetilde\chi_a$ is the [multilinear extension](../../../../TheoryOfComputation/hierarchy-theorems-and-barriers/algebrization-barrier/multilinear-ext.md) of the Boolean function $b \mapsto [\,b_i = 1$ for every $i$ with $a_i = 1\,]$.

At depth zero the trajectory is its initial word. This is the algebraic compatibility used when the folding is run in lockstep with a sum-check; it is not a soundness statement for a commitment protocol.

## Sources

- Hadas Zeilberger, Binyi Chen, Ben Fisch, "BaseFold: Efficient Field-Agnostic Polynomial Commitment Schemes from Foldable Codes", CRYPTO (2024), IACR ePrint 2023/1705, §4.
