# NP-hardness of the antibiotic time machine

**Problem.** Bacterial genotypes form a finite state set $S$ of size $d$, state $1$ being the wild type. Each of $K$ available antibiotics acts on a population as a row-stochastic $d\times d$ matrix $T$, with $t_{ij}$ the probability that a bacterium of genotype $i$ has genotype $j$ after treatment with that drug. Starting from the pure wild-type population $s=(1,0,\dots,0)$, a treatment plan of length $N$ is a sequence $T_1,\dots,T_N$ from the set $\mathcal T$ of drug matrices. The **time machine** problem asks for the plan that maximizes the probability of returning to the wild type,

$$\mathcal{TM}(d,K,N)=\max_{T_1,\dots,T_N\in\mathcal T}\ s\,T_1T_2\cdots T_N\,s^{\top},$$

so as to reverse resistance mutations that earlier treatments may have selected. The **decision version** asks, for a threshold $\alpha\in[0,1]$, whether some plan achieves $s\,T_1\cdots T_N\,s^\top\ge\alpha$.

**Theorem.** The time machine decision problem is NP-hard, already for $\alpha=1$; consequently the time machine optimization problem is NP-hard.

## Sources

- Ngoc M. Tran, Jed Yang, "Antibiotics Time Machine is NP-hard", published as "Antibiotics Time Machines Are Hard to Build", *Notices of the American Mathematical Society* 64 (2017), 1136–1140, <https://doi.org/10.1090/noti1590>; preprint arXiv:1505.02694, <https://doi.org/10.48550/arXiv.1505.02694>. Numbering of the arXiv version: Section 1 (problem (1) and decision version (2), Theorems 1 and 2), Section 2 (reduction construction from 3-SAT), Section 3 (Lemmas 3 and 4, proof of the main theorem).
