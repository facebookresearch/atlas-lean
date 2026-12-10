# Allocation of a read pair

For alignable sets $S_1, \dots, S_N$ of bin pairs and contact
probabilities $\pi$, read $i$ is allocated to a bin pair $(j, k)$ whose E-step weight
$\pi_{(j,k)} \mathbf 1[(j, k) \in S_i] / \sum_{(j',k') \in S_i} \pi_{(j',k')}$ exceeds $1/2$ when
one exists (a chosen one), and to no bin pair (`none`) otherwise.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", last paragraph.
