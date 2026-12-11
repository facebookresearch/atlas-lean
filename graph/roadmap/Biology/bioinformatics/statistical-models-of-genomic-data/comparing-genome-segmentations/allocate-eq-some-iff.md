# Allocation to the bin pair whose posterior probability exceeds one half

For alignable sets
$S_1, \dots, S_N$ of bin pairs, contact probabilities $\pi$ with nonnegative entries and a read
$i$ with $\sum_{(j,k) \in S_i} \pi_{(j,k)} > 0$, read $i$ is allocated to the bin pair $p$ exactly
when its E-step weight
$\pi_p \mathbf 1[p \in S_i] / \sum_{(j',k') \in S_i} \pi_{(j',k')}$ exceeds $1/2$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", last paragraph.
