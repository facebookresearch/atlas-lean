# Eshel–Feldman theorem on recombination, disequilibrium and epistasis

In a two-locus haploid selection model, the mean fitness one generation later is affine in the recombination fraction with slope minus the epistasis times the post-selection linkage disequilibrium, so recombination raises next-generation mean fitness exactly when these two have opposite signs.

Let haploid genotypes $AB, Ab, aB, ab$ have frequencies $x_1, \dots, x_4$ and fitnesses $w_1, \dots, w_4 > 0$; after selection the normalized frequencies are $x_i^{*} = x_iw_i/\bar w$ with disequilibrium $D^{*} = x_1^{*}x_4^{*} - x_2^{*}x_3^{*}$; recombination with fraction $r \in [0, 1/2]$ then gives $x_1' = x_1^{*} - rD^{*}$, $x_4' = x_4^{*} - rD^{*}$, $x_2' = x_2^{*} + rD^{*}$, $x_3' = x_3^{*} + rD^{*}$. Let $\varepsilon = w_1 + w_4 - w_2 - w_3$.

**Theorem (Eshel and Feldman, 1970).** Under the hypotheses above, the mean fitness of the next generation is $\bar w_{t+1} = \sum_iw_ix_i^{*} - r\,\varepsilon\,D^{*}$, hence

$$
\frac{\partial \bar w_{t+1}}{\partial r} = -\,\varepsilon\,D^{*}, \qquad \frac{\partial \bar w_{t+1}}{\partial r} > 0 \iff \varepsilon\,D^{*} < 0.
$$

The sign of $D^{*}$ is not determined by the additive epistasis alone: from linkage equilibrium, $D^{*}$ has the sign of $w_1w_4 - w_2w_3$, and fitnesses $5, 3, 3, 1.5$ give $\varepsilon > 0$ but $D^{*} < 0$.

## Depends on

- [Diploid two-locus viability selection followed by meiosis](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/two-locus-viability-selection-with-recombination.md)
- [Linkage disequilibrium after one generation of recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-recombine.md)

## Proof depends on

- [Diploid two-locus viability selection followed by meiosis](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/two-locus-viability-selection-with-recombination.md)
- [Linkage disequilibrium after one generation of recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-recombine.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-locus haploid selection and recombination recursion.
2. Affine dependence of next-generation mean fitness on $r$.
3. Sign of the post-selection disequilibrium.

## Sources

- [I. Eshel and M. W. Feldman, *On the evolutionary effect of recombination*, Theor. Popul. Biol. 1 (1970), 88–100](https://doi.org/10.1016/0040-5809%2870%2990043-2)
