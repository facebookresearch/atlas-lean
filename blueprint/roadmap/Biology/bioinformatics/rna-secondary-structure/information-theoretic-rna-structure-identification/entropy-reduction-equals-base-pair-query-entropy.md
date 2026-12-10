# Entropy reduction equals base-pair query entropy

This page measures how much a yes/no question about one base pair lowers the uncertainty of a Boltzmann ensemble of RNA secondary structures. It compares the structural entropy of the ensemble before the ensemble is split by the answer and after.

**Setting.** Let $\Omega$ be a (sampled) Boltzmann ensemble of secondary structures of an RNA sequence, each structure $s$ having probability $p(s)$. Its *structural entropy* is $H(\Omega)=-\sum_{s\in\Omega}p(s)\log_2p(s)$. A base pair $(i,j)$ is a pairing of nucleotides $i$ and $j$. A *bit query* asks whether a base pair $(i,j)$ is present. It is the Bernoulli random variable $X_{i,j}(s)=\mathbf 1[(i,j)\in s]$ with $\mathbb{P}(X_{i,j}=1)=p_{i,j}$, the base-pairing probability $p_{i,j}=\sum_{s\in\Omega}p(s)\,\mathbf 1[(i,j)\in s]$. Its Shannon entropy is $H(X_{i,j})$. It splits $\Omega$ into $\Omega_0^{i,j}=\{s\in\Omega:X_{i,j}(s)=0\}$ and $\Omega_1^{i,j}=\{s\in\Omega:X_{i,j}(s)=1\}$, written $\Omega_0$ and $\Omega_1$. Each block carries the renormalized distribution $p(s)/\sum_{s'\in\Omega_k}p(s')$. The *conditional entropy* is $H(\Omega\mid X_{i,j})=(1-p_{i,j})H(\Omega_0)+p_{i,j}H(\Omega_1)$. The *entropy reduction* is $R(\Omega,X_{i,j})=H(\Omega)-H(\Omega\mid X_{i,j})$.

**Proposition.** For every base pair,

$$
R(\Omega,X_{i,j})=H(X_{i,j})=-p_{i,j}\log_2p_{i,j}-(1-p_{i,j})\log_2(1-p_{i,j}).
$$

## Expansion

Because $X_{i,j}$ is a function of the structure, $H(\Omega)=H(\Omega,X_{i,j})=H(X_{i,j})+H(\Omega\mid X_{i,j})$ by the chain rule, which gives the entropy-reduction identity.

## Depends on

- [Base-pair probability](../mccaskill-partition-function-for-rna-folding/pair-prob.md)

## Proof depends on

- [Chain rule for entropy](../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)

## Sources

- Thomas J. X. Li, Christian M. Reidys, "On an enhancement of RNA probing data using Information Theory", arXiv:1909.05744: Section 4, Proposition 2. <https://doi.org/10.48550/arXiv.1909.05744>
