# Decoding a stable ring word into a two-counter configuration

Let $\ell_0,\ldots,\ell_{q-1}$, with $q\ge 1$, be the distinct instruction labels of a machine with two nonnegative counters, indexed with the initial label first. A machine configuration consists of an instruction label followed by the two counter values. In the machine-like word for the two-counter simulation, the stable phase is the one with $P_1P_2P_3P_4P_5=\mathrm{RFRFF}$. For a word in this phase with $a_6<q$, its decoded machine configuration is $(\ell_{a_6},a_3,a_4)$: the numbers of vacant positions immediately after the blocks $B_3$ and $B_4$, before the next robot, supply the counter values, and the corresponding number after $B_6$ supplies the instruction index.

## Depends on

- [Machine-like ring words for the two-counter simulation](machine-like-ring-word.md)

## Proof depends on

None.

## Sources

- Arnaud Sangnier, Nathalie Sznajder, Maria Potop-Butucaru and Sébastien Tixeuil, "Parameterized Verification of Algorithms for Oblivious Robots on a Ring", Formal Methods in Computer-Aided Design (FMCAD), 2017, doi:10.23919/FMCAD.2017.8102262; arXiv:1706.05193v1, Section 3, Theorem 2 proof sketch and Table 1, pp. 9–10.
