# Certified evaluation of the expected site frequency spectrum for piecewise-constant population size

This page covers a research target. For a population whose size is piecewise constant, with finitely many epochs of positive sizes and rational breakpoints, the expected epoch lengths $\mathbb{E}[T_k]$ of the coalescent have closed forms as finite sums of exponentials, and the [expected site frequency spectrum](integral-sfs-of-indep.md) $\mathbb{E}[\xi_i]$ is $\theta$ times a fixed linear image of $(\mathbb{E}[T_k])_k$. The target is an interval-arithmetic algorithm, with outward rounding as the model of enclosure, that returns enclosures of every $\mathbb{E}[\xi_i]$ with rigorous error bounds, despite the cancellation between terms of alternating sign in the closed form.

## Depends on

- [Piecewise-constant population-size history](piecewise-history.md)
- [Clock and epoch lengths of the variable-size coalescent](deterministic-coalescent-time-change.md)
- [Expected site frequency spectrum under variable population size](variable-sfs.md)

## Proof depends on

- [Mean coalescent epoch lengths from population-size jumps](sign-change-complexity-and-demographic-identifiability/epoch-means-from-size-jumps.md)
- [Expected SFS under a variable population size](integral-sfs-of-indep.md)
- [Constant-size check: the spectrum at unit relative size is $\theta/i$](variable-sfs-inv-choose-two.md)

## Expansion

Specify the input representation, interval operations (including exponentiation) and precision rule. State the outward-rounding guarantee: each returned interval contains the corresponding $\mathbb{E}[\xi_i]$ and has an explicit width bound that accounts for cancellation.

## Sources

- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data, *PLoS Genet.* 5 (2009), e1000695, <https://doi.org/10.1371/journal.pgen.1000695> (the spectrum computed numerically on grids).
