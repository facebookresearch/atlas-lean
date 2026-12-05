# Equivalent dose in a tissue or organ

Equivalent dose in one tissue combines its mean absorbed doses from different radiation types using radiation weighting factors.

For tissue $T$, let $D_{T,R}$ be the contribution in gray of radiation category $R$ to the tissue-mean absorbed dose. For a finite set of contributions with prescribed dimensionless radiation weighting factors $w_R$, define

$$
H_T=\sum_R w_R D_{T,R}.
$$

$H_T$ is reported in sieverts, not grays. Both units have dimension energy per mass; the name distinguishes the weighted protection quantity from absorbed dose. Weighting over radiation categories leaves a quantity for one tissue, not a whole-body average.

## Depends on

- [Mean absorbed dose in a tissue](absorbed-dose-and-mean-tissue-dose.md)

## Proof depends on

None.

## Sources

- D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.), [*Nuclear Medicine Physics: A Handbook for Teachers and Students*](https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf), IAEA (2014), §3.2.3.1, equation (3.2) and the mixed-radiation sum.
