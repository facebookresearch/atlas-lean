# Exponent map of Safonov’s monomial substitutions

**Lemma (Pemantle–Wilson–Melczer, §2.4, proof idea for Theorem 2.41, p. 67).** Let $d\ge 1$ and $\boldsymbol z=(z_1,\ldots,z_d)$. Take a finite sequence of substitutions, each replacing one variable $z_i$ by $z_i z_j$ for distinct indices $i,j$ and leaving the other variables fixed. There is a nonnegative integral unimodular matrix $M$ such that the sequence sends every monomial $\boldsymbol z^{\boldsymbol r}=\prod_{\ell=1}^d z_\ell^{r_\ell}$ to $\boldsymbol z^{M\boldsymbol r}$, with the nonnegative integer exponents $\boldsymbol r$ written as a column.

One substitution leaves all exponents except $r_j$ unchanged and replaces $r_j$ by $r_j+r_i$. Its matrix is the identity with row $i$ added to row $j$, so it is nonnegative and unimodular. Composing the substitutions multiplies these matrices. The resulting vector $M\boldsymbol r$ gives the first $d$ coefficient indices in the [generalized diagonal](matrix-diagonal.md) of Definition 2.40 (p. 66).

## Depends on

- [Generalized diagonal specified by a unimodular matrix](matrix-diagonal.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, §2.4, [proof idea for Theorem 2.41, p. 67](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=67), and [Definition 2.40, p. 66](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=66).
