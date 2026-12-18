# Conditional likelihood at an event-tree cut

Use the demographic graph of an event tree, with pulse probabilities strictly between zero and one and reciprocal size histories integrable on bounded time intervals within each segment. In the lookdown construction, assign each sampled leaf a countably infinite set of lineages with distinct positive integer labels, using disjoint label sets for different leaves. If $n_{\mathrm{tot}}$ is the total sample count, give the sampled lineages exactly the labels $1,\ldots,n_{\mathrm{tot}}$ and use larger labels for unsampled lineages. Trace labels backward without changing them: at a split both child sets enter the parent, and at a pulse each label is routed independently to one of the two parents with the stated pulse probabilities. In forward time, each pair of labels $i<j$ in a segment $v$ has an independent Poisson copying clock with instantaneous rate $1/\eta_v(t)$, independent of the pulse choices. At a ring, the allele at $i$ replaces the allele at $j$. Alleles are either ancestral or derived, and no mutation occurs between the cut and the sampled leaves below it.

For each segment $v$, let $n_v$ be the sum of the sample counts over the distinct leaves reachable from $v$ by a directed path, including the path of length zero. Track the $n_v$ lowest labels present in $v$, and let $X_v(t_v)$ be their derived count at a finite elapsed time $t_v$ in that segment. At a sampled leaf $d$, the tracked lineages are its sample, so its observed derived count is $Z_d=X_d(0)$.

Let $E$ be an event-tree node with block $K_E$ and sampled leaves $L_E$ below it. Fix a cut by choosing a time $t_v$ in each segment $v\in K_E$, and write $\mathbf t=(t_v)_{v\in K_E}$. For integer count vectors $\mathbf x=(x_v)_{v\in K_E}$ and $\mathbf z=(z_d)_{d\in L_E}$, take $0\le x_v\le n_v$ and $0\le z_d\le n_d$. Use the exchangeable conditional law at the cut: given the lineage labels and $\mathbf x$, the derived labels in each tracked set form a uniform subset of size $x_v$, chosen independently across segments. Propagate these alleles to the leaves by the lookdown transmission just described. Labels above the tracked sets are not needed for this sampling law: all sampled labels present at the cut are tracked, and a higher label cannot copy onto a lower one. The conditional likelihood is

$$
\ell_E(\mathbf z\mid\mathbf x;\mathbf t)
=\Pr\bigl((Z_d)_{d\in L_E}=\mathbf z\mid (X_v(t_v))_{v\in K_E}=\mathbf x\bigr),
$$

with the right side interpreted using that conditional sampling law for the prescribed count vector.

## Depends on

- [Demographic graph with splits and admixture pulses](momi-demographic-graph.md)
- [The event tree of a demographic graph](momi-event-tree.md)

## Proof depends on

None.

## Sources

- J. Kamm, J. Terhorst, R. Durbin and Y. S. Song, "Efficiently inferring the demographic history of many populations with allele count data", J. Amer. Statist. Assoc. 115 (2020), 1472–1487, doi:10.1080/01621459.2019.1635482; bioRxiv doi:10.1101/287268, version posted March 23, 2018, Section 3.2, Equation (4), Appendix A.1, and Appendix A.2 (exchangeability used in the proof of Lemma 7).
