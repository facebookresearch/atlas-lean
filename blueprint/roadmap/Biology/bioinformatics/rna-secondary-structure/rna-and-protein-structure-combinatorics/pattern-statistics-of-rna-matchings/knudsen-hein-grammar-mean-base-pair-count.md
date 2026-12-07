# Knudsen–Hein grammar mean base-pair count

This page is about the Knudsen–Hein stochastic context-free grammar for RNA secondary structures. It asks how many base pairs a random structure with $n$ nucleotides drawn from the grammar has on average, to leading order in $n$, as a function of the rule probabilities.

**Model.** The Knudsen–Hein stochastic context-free grammar (used by the Pfold RNA structure predictor) generates secondary structures by the rules

$$S\to LS\ (p_1)\mid L\ (q_1),\qquad L\to dFd'\ (p_2)\mid s\ (q_2),\qquad F\to dFd'\ (p_3)\mid LS\ (q_3),$$

with $p_i+q_i=1$ and $p_i,q_i>0$ for $i=1,2,3$. Here $s$ is an unpaired base and $d\,d'$ a base pair. The probability of a structure derived from $S$ is the product of the probabilities of the rules used. A random structure with $n$ nucleotides is drawn with these probabilities from the structures with $n$ nucleotides. The probability generating functions in the number $n$ of nucleotides satisfy $S=p_1LS+q_1L$, $L=p_2z^2F+q_2z$ and $F=p_3z^2F+q_3LS$, so

$$p_2q_3z^2S(z)^2-(1-p_1q_2z)(1-p_3z^2)S(z)+q_1q_2z(1-p_3z^2)=0 .$$

The grammar is consistent ($S(1)=1$) iff $(1+q_1)q_2\ge1$. The dominant singularity of $S$ is a square-root branch point $\rho_0$. It is the smallest positive root of $R(z)=(1-p_1q_2z)^2(1-p_3z^2)-4p_2q_1q_2q_3z^3$, with $1\le\rho_0<\min\{1/(p_1q_2),1/\sqrt{p_3}\}$. Since $R(1)=q_3(p_2-q_1q_2)^2$, $\rho_0>1$ except on the boundary $(1+q_1)q_2=1$ of the consistent region, where $\rho_0=1$.

**Theorem.** Let $\mathbb X^{bp}_n$ count the base pairs in a random structure with $n$ nucleotides drawn from the grammar. For base pairs, $\mathbb E\mathbb X^{bp}_n\sim\frac{\alpha}{\gamma}n$ with $\alpha=1-p_1q_2\rho_0$ and $\gamma=3-p_1q_2\rho_0-p_3\rho_0^2-p_1p_3q_2\rho_0^3$.

## Expansion

Marking base pairs by a variable $u$ turns the grammar equations into an algebraic system for $S(z,u)$, and the dominant singularity $\rho(u)$ moves analytically with $u$ near $u=1$. The quasi-powers theorem (Hwang; Flajolet–Sedgewick) then gives the mean $\mu n$, $\mu=-\rho'(1)/\rho(1)$.

## Sources

- Svetlana Poznanovik, Christine E. Heitsch, "Asymptotic distribution of motifs in a stochastic context-free grammar model of RNA folding", arXiv:1204.3670 (2012), Theorem 4.2 (Section 4, base pairs), <https://doi.org/10.48550/arXiv.1204.3670>.
