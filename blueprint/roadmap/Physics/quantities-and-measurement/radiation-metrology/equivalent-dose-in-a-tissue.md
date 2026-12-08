# Equivalent dose in a tissue or organ

Equivalent dose in one tissue combines its mean absorbed doses from different radiation types using radiation weighting factors.

For a finite mass measure $m$, let $T$ be a measurable tissue or organ with $m(T)>0$. For each radiation category $R$ in a finite set of contributions, let $E_R$ be the signed measure of mean energy imparted during the exposure. Its contribution to the tissue-mean absorbed dose is $D_{T,R}=E_R(T)/m(T)$ in gray, with energy in joules and mass in kilograms. With prescribed dimensionless radiation weighting factors $w_R$, define

$$
H_T=\sum_R w_R D_{T,R}.
$$

$H_T$ is reported in sieverts, not grays. Both units have dimension energy per mass; the name distinguishes the weighted protection quantity from absorbed dose. Weighting over radiation categories leaves a quantity for one tissue, not a whole-body average.

## Expansion

Statement prerequisites:

- [Mean absorbed dose in a tissue](absorbed-dose-and-mean-tissue-dose.md)

## Sources

- D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.), [*Nuclear Medicine Physics: A Handbook for Teachers and Students*](https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf), IAEA (2014), §3.2.3.1, equation (3.2) and the mixed-radiation sum.
