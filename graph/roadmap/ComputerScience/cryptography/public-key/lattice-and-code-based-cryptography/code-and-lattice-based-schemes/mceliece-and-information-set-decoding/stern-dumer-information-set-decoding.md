# Stern meet-in-the-middle information-set decoding

Stern's meet-in-the-middle information-set decoding allows small weight $p = p_1 + p_2$ inside an augmented $(k + \ell)$-column window and matches two candidate lists on an $\ell$-bit partial syndrome to search for weight-$t$ error vectors.

Let $1 \le k < n$, $r = n - k$, and $1 \le t \le r$. Fix integer tuning parameters $\ell \in [0, r]$, $p_1, p_2 \ge 0$ with $p = p_1 + p_2 \le t$, and $k_1, k_2 \ge 0$ with $k_1 + k_2 = k + \ell$, $p_1 \le k_1$, $p_2 \le k_2$, and $t - p \le r - \ell$. In one iteration, partition $\{1, \dots, n\}$ uniformly at random into $J_1$ (size $k_1$), $J_2$ (size $k_2$), and $K$ (size $r - \ell$). When partial Gaussian elimination puts $H$ into block form with an $(r - \ell) \times (r - \ell)$ identity on $K$ and zero on the top $\ell$ rows of $K$, write the top $\ell$-bit target syndrome as $s_{\mathrm{top}} \in \mathbb{F}_2^\ell$ and build the two lists of sizes $L_1 = \binom{k_1}{p_1}$ and $L_2 = \binom{k_2}{p_2}$ indexing all weight-$p_1$ vectors on $J_1$ and weight-$p_2$ vectors on $J_2$ by their $\ell$-bit projections.

Whenever the error vector $e$ matches the split $(p_1, p_2, t - p)$, its pair $(e_{J_1}, e_{J_2})$ produces a collision between the two $\ell$-bit projection lists and passes the remaining $r - \ell$ row checks.

## Proof sketch

Because the top $\ell$ rows vanish on $K$, the top-$\ell$ syndrome constraint

$$
H_{\mathrm{top}, J_1} e_{J_1}^{\mathsf T} + H_{\mathrm{top}, J_2} e_{J_2}^{\mathsf T} = s_{\mathrm{top}}
$$

holds necessarily for the true error vector, so hash-table lookup on the $\ell$-bit projection finds it.

## Depends on

- [Binary syndrome decoding and Goppa code indistinguishability](syndrome-decoding-problem.md)
- [Prange's information-set decoding success probability](prange-information-set-decoding.md)

## Proof depends on

- [Binary syndrome decoding and Goppa code indistinguishability](syndrome-decoding-problem.md)
- [Prange's information-set decoding success probability](prange-information-set-decoding.md)
- [Existence of the reduced row echelon form](../../../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- J. Stern, "A method for finding codewords of small weight", *Coding Theory and Applications*, LNCS 388, Springer, 1989, pp. 106–113 ([DOI 10.1007/bfb0019850](https://doi.org/10.1007/bfb0019850)).
- A. Becker, A. Joux, A. May, and A. Meurer, "Decoding Random Binary Linear Codes in $2^{n/20}$: How $1 + 1 = 0$ Improves Information Set Decoding", *EUROCRYPT 2012*, LNCS 7237, Section 2 ([DOI 10.1007/978-3-642-29011-4_31](https://doi.org/10.1007/978-3-642-29011-4_31)).
