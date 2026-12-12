# Lemma 1: the observed alignments have probability one

For alignable sets
$S_1, \dots, S_N$ of bin pairs and every read $i$, the alignment likelihood of the observed
alignment vector $Y_i = (\mathbf 1[q \in S_i])_q$ is
$\prod_q [\mathbf 1(Y_{i,q} = 1, q \in S_i) + \mathbf 1(Y_{i,q} \ne 1, q \notin S_i)] = 1$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", Lemma 1.
