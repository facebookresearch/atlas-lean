# Household critical coverage compared with one minus inverse R0

Consider the [households epidemic with two levels of mixing](ball-mollison-scalia-tomba-households-threshold-r-two-levels-of-mixing.md) in a growing epidemic, $R_*>1$. Let $R_0>1$ be the household basic reproduction number on the [dominant-eigenvalue page](../tendsto-expected-cases-rpow.md). Let $p_C\in[0,1)$ be the critical proportion of the population whose uniform vaccination with a perfect vaccine reduces the household threshold parameter $R_*$ to one. Let $R_V=1/(1-p_C)$ be the perfect-vaccine-associated reproduction number.

Then

$$
p_C\ge1-\frac{1}{R_0},
$$

and

$$
p_C>1-\frac{1}{R_0}\quad\Longleftrightarrow\quad R_V>R_0.
$$

## Depends on

- [Threshold for epidemics with two levels of mixing](ball-mollison-scalia-tomba-households-threshold-r-two-levels-of-mixing.md)
- [The household R0 is the dominant eigenvalue](../tendsto-expected-cases-rpow.md)
- [Perfect-vaccine-associated household reproduction number](perfect-vaccine-associated-household-reproduction-number.md)
- [Household vaccine-associated reproduction number compared with R0](household-vaccine-reproduction-number-compared-with-r0.md)

## Proof depends on

- [The household R0 is the dominant eigenvalue](../tendsto-expected-cases-rpow.md)
- [Perfect-vaccine-associated household reproduction number](perfect-vaccine-associated-household-reproduction-number.md)
- [Household vaccine-associated reproduction number compared with R0](household-vaccine-reproduction-number-compared-with-r0.md)
- The comparison of critical coverages using the defining reciprocal for $R_V$, with $R_0>1$ and $0\le p_C<1$.

## Expansion

Resolve the household comparison page's model hypotheses and Section 7.1 proof dependencies in arXiv v2. State the strict critical-coverage condition using the fully defined household parameter $n_H$ from Theorem 1(b), retaining the source's exact condition $n_H>3$. Provide the graph prerequisite for converting the reproduction-number inequality into the critical-coverage inequality.

## Sources

- F. Ball, L. Pellis and P. Trapman, *Reproduction numbers for epidemic models with households and other social structures II: Comparisons and implications for vaccination*, Mathematical Biosciences 274 (2016), 108–139. <https://doi.org/10.1016/j.mbs.2016.01.006> Accepted author version, <https://arxiv.org/abs/1410.4469v2>, Section 2.7, definition of $R_V$; Section 3.1.1, "Main theorem", Theorem 1(b). The theorem numbering here is that of arXiv v2.
