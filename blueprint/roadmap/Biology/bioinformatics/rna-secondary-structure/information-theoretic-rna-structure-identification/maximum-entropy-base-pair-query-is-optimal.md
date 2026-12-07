# Maximum-entropy base-pair query is optimal

This page asks which yes/no question about a single base pair best splits a Boltzmann ensemble of RNA secondary structures. It compares base pairs by how balanced the split is and by how much the split lowers the structural entropy.

**Setting.** Let $\Omega$ be a (sampled) Boltzmann ensemble of secondary structures of an RNA sequence, each structure $s$ having probability $p(s)$. Its *structural entropy* is $H(\Omega)=-\sum_{s\in\Omega}p(s)\log_2p(s)$. A base pair $(i,j)$ is a pairing of nucleotides $i$ and $j$. A *bit query* asks whether a base pair $(i,j)$ is present. It is the Bernoulli random variable $X_{i,j}(s)=\mathbf 1[(i,j)\in s]$ with $\mathbb{P}(X_{i,j}=1)=p_{i,j}$, the base-pairing probability. Its entropy is $H(X_{i,j})=-p_{i,j}\log_2p_{i,j}-(1-p_{i,j})\log_2(1-p_{i,j})$. It splits $\Omega$ into $\Omega_0^{i,j}=\{s\in\Omega:X_{i,j}(s)=0\}$ and $\Omega_1^{i,j}=\{s\in\Omega:X_{i,j}(s)=1\}$, with probabilities $\mathbb{P}(\Omega_k^{i,j})=\sum_{s\in\Omega_k^{i,j}}p(s)$. Each block carries the renormalized distribution $p(s)/\mathbb{P}(\Omega_k^{i,j})$. The *conditional entropy* is $H(\Omega\mid X_{i,j})=(1-p_{i,j})H(\Omega_0^{i,j})+p_{i,j}H(\Omega_1^{i,j})$. The *entropy reduction* is $R(\Omega,X_{i,j})=H(\Omega)-H(\Omega\mid X_{i,j})$.

**Proposition.** If $(i_0,j_0)$ maximizes $H(X_{i,j})$, then for every $(i,j)$:

$$
\big|\mathbb{P}(\Omega_0^{i_0,j_0})-\mathbb{P}(\Omega_1^{i_0,j_0})\big|\le\big|\mathbb{P}(\Omega_0^{i,j})-\mathbb{P}(\Omega_1^{i,j})\big|,\qquad R(\Omega,X_{i_0,j_0})\ge R(\Omega,X_{i,j}).
$$

## Expansion

Binary entropy is symmetric about $1/2$ and increasing in $\min(p,1-p)$. So the maximum-entropy pair is the one with $p_{i,j}$ closest to $1/2$, which gives the most balanced split and the largest reduction. Iterating such queries builds an *ensemble tree* whose leaves have low entropy. In practice the answers come from chemical probing data, which is how the framework improves target identification from probing.

## Depends on

- [Base-pair probability](../mccaskill-partition-function-for-rna-folding/pair-prob.md)

## Proof depends on

- [Entropy reduction equals base-pair query entropy](entropy-reduction-equals-base-pair-query-entropy.md)

## Sources

- Thomas J. X. Li, Christian M. Reidys, "On an enhancement of RNA probing data using Information Theory", arXiv:1909.05744: Section 4, Proposition 3. <https://doi.org/10.48550/arXiv.1909.05744>
