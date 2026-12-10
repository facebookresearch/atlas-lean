# Expected subnetwork score is linear in size

This page asks how the expected score of a random subnetwork of a protein–protein interaction network depends on its number of nodes when the p-values of its nodes follow the null hypothesis.

**Setting.** Each node has an aggregated p-value $x$ and the additive node score $S(x) = (a - 1)\big(\log x - \log \tau\big)$, where $0 < a < 1$ is the fitted shape parameter of the $\mathrm{Beta}(a, 1)$ signal component of a beta-uniform mixture and $\tau \in (0, 1)$ is the significance threshold. A subnetwork's score is the sum of its node scores, $\sum_{x \in \mathrm{net}} S(x)$, where $\mathrm{net}$ is the set of p-values of its nodes; its size $k$ is its number of nodes. In a random subnetwork the node p-values are i.i.d. under the null hypothesis, that is, uniform on $(0, 1)$, and the expected node score $\mathbb{E}[S(x)]$ is the mean of $S(x)$ for $x$ drawn from that law.

**Proposition.** The expected score of a random subnetwork of size $k$ is $\mathbb{E}\big[\sum_{x \in \mathrm{net}} S(x)\big] = k\,\mathbb{E}[S(x)]$, so it scales linearly with size. If the threshold makes the expected node score negative, the expected score of a random subnetwork decreases linearly in its size, strictly decreasing in $k$.

**Remark.** The source chooses the FDR, and hence $\tau$, so that this expectation is negative, as for local sequence alignment, to discourage the optimization from collecting as many nodes as possible regardless of signal. The proposition concerns expectations only; it does not assert that a maximal-scoring subnetwork can never span the network.

## Sources

- M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar, T. Müller, "Identifying functional modules in protein–protein interaction networks: an integrated exact approach", Bioinformatics (2008), Section 3.1.2, <https://doi.org/10.1093/bioinformatics/btn161> (PMC2718639).
