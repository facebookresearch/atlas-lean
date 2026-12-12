# At most one bin pair has posterior probability exceeding one half

For alignable sets
$S_1, \dots, S_N$ of bin pairs, contact probabilities $\pi$ with nonnegative entries and a read
$i$ with $\sum_{(j,k) \in S_i} \pi_{(j,k)} > 0$, if the E-step weights of read $i$ at bin pairs
$p$ and $p'$ both exceed $1/2$, then $p = p'$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", last paragraph.
