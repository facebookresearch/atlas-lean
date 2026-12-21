# Entropy-maximising transitions on allowed paths

Fix a primitive zero-one matrix $A$ on a nonempty finite alphabet. A path must follow its allowed edges, but an invariant law on paths need not be Markov. The positive Perron vectors pick transition probabilities from the adjacency data alone. The distinction between admissibility and probability is already visible on binary paths with no consecutive ones.

## Expansion

- Let $Ar=\lambda r$ and $l^\mathsf{T}A=\lambda l^\mathsf{T}$ with $l,r>0$ and $\sum_il_ir_i=1$. Prove that $Q_{ij}=A_{ij}r_j/(\lambda r_i)$ has row sums one (stated without proof in Paulin, 2026–27, §12.3.3).
- Prove that $Q_{ij}>0$ exactly when $A_{ij}=1$ (stated without proof in Paulin, 2026–27, §12.3.3).
- Prove that $s=(l_ir_i)_i$ is the unique $Q$-stationary probability vector (Paulin, 2026–27, Remarque 12.23).
- Prove that the stationary Markov law of $(Q,s)$ gives each allowed word $i_0\cdots i_{n-1}$ the mass $l_{i_0}r_{i_{n-1}}\lambda^{-(n-1)}$ (not covered in Paulin, 2026–27, §12.3.3).
- Prove that the stationary Markov law of a transition matrix $P$ and a $P$-stationary probability $\nu$ has entropy $-\sum_{i,j}\nu_iP_{ij}\ln P_{ij}$ for the shift on one-sided and on two-sided paths (Paulin, 2026–27, Proposition 6.4).
- Prove that the stationary Markov law of $(Q,s)$ has entropy $\ln\lambda$ (Paulin, 2026–27, proof of Théorème 12.24).
- Let $Ar=\lambda r$, $l^\mathsf{T}A=\lambda l^\mathsf{T}$ with $l,r>0$ and $\sum_i l_i r_i=1$. Verify that $Q_{ij}=A_{ij}r_j/(\lambda r_i)$ has row sums one and stationary weights $s_i=l_i r_i$. The probability of an allowed word of $n$ symbols telescopes to $l_{i_0}r_{i_{n-1}}\lambda^{-(n-1)}$; the corresponding Parry law has rate $\ln\lambda$.
- Prove this is the **unique** maximiser among all shift-invariant Borel probabilities on the allowed one- or two-sided paths. For any such law, each conditional next-symbol law given a positive-mass finite history can use only edges out of its last vertex $i$. Its entropy is bounded by its cross-entropy against $Q_{i\cdot}$. The mean cross-entropy is $\ln\lambda$, since the terms $\ln r_i-\ln r_j$ cancel by stationarity. The finite-history conditional entropies decrease to the rate by the block chain rule. If the rate reaches the bound, every finite-history inequality is an equality. Gibbs' equality case then gives the row of $Q$ after every positive history; stationarity and uniqueness of its stationary vector fix every cylinder mass.
- Prove that for $p\in(0,1)$ the only transition matrix on $\{0,1\}$ with $P_{00}=p$ whose Markov law is supported on the paths with no two consecutive ones has rows $(p,1-p)$ and $(1,0)$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that this matrix has the unique stationary probability vector $(1,1-p)/(2-p)$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that the corresponding Markov law $\mu_p$ has entropy $[-p\ln p-(1-p)\ln(1-p)]/(2-p)$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that $p\mapsto[-p\ln p-(1-p)\ln(1-p)]/(2-p)$ on $(0,1)$ has its unique maximum at $p=1/\beta$, with value $\ln\beta$, where $\beta=(1+\sqrt5)/2$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that $\Theta(\omega)=\sum_{k\ge0}\omega_k\beta^{-k-1}$ maps the one-sided paths with no two consecutive ones into $[0,1]$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that $\Theta$ is continuous (Paulin, 2026–27, solution of Exercise E.47).
- Prove that for $x\in[0,1)$ the greedy digits $\omega_n=\lfloor\beta^{n+1}x-\sum_{i<n}\omega_i\beta^{n-i}\rfloor$ form a path with no two consecutive ones and $\Theta(\omega)=x$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that $\Theta(1,0,1,0,\ldots)=1$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that $\varphi(\Theta(\omega))=\Theta(\sigma\omega)$ for $\varphi(x)=\{\beta x\}$ whenever $\sigma\omega$ is not the path $1,0,1,0,\ldots$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that $\Theta$ is injective on the paths none of whose shifts is the path $1,0,1,0,\ldots$ (Paulin, 2026–27, solution of Exercise E.47).
- Prove that $\Theta_*\mu_{1/\beta}$ has density $\beta/(2-p)$ on $(0,1/\beta)$ and $1/(2-p)$ on $(1/\beta,1)$ with respect to Lebesgue measure, at $p=1/\beta$ (stated without proof in Paulin, 2026–27, solution of Exercise E.47).
- Prove that the shift with the law $\mu_{1/\beta}$ is mixing (Paulin, 2026–27, solution of Exercise E.47).
- Prove that a mod-zero isomorphism of probability-preserving systems carries a mixing system to a mixing system (used without proof in Paulin, 2026–27, solution of Exercise E.47).
- Prove that for $\mu_p$-almost every path the frequency of the digit $0$ is $1/(2-p)$ (not covered in Paulin, 2026–27, §6.4).
- Identify the maximising one-sided law on the interval by $x=\sum_{k\ge0}\omega_k\beta^{-k-1}$. The first-digit intervals have interiors $(0,1/\beta)$ and $(1/\beta,1)$; their cylinder refinements shrink, with only countably many ambiguous endpoints. Greedy digits invert this map off the endpoints and their preimages, and the shift becomes $x\mapsto\{\beta x\}$ there. The pushed law has constant densities $\beta/(2-p)$ and $1/(2-p)$ on the two intervals respectively at $p=1/\beta$: their masses are the stationary weights, and subdivision by the two branches gives the same cylinder ratios as $Q$. In particular the frequency of zero digits is $1/(2-p)$ almost surely by the stationary state law and ergodicity. This interval law is mixing and has entropy $\ln\beta$.

## Depends on

- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Stationary Markov path laws and their entropy](stationary-laws-on-markov-paths.md)
- [Mod-zero isomorphism of systems](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

- [Positive left and right Perron vectors](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [Gibbs’ entropy bound](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md)
- [Equality characterisation](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-iff.md)
- [Invariance of entropy under mod-zero isomorphism](../kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, E.47 and solution, pp. 158, 161–163, and §12.3.3, Remark 12.23 and Theorem 12.24, pp. 350–354. The conditional-law argument above gives the equality case directly.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §11.3, Proposition 11.8, pp. 111–114, and E.11.63, Part IV(3), p. 116 (golden digits and their frequency).
- Université Paris-Saclay, [M2 ergodic theory, TD 4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), 2024–25, exercise 5, pp. 1–2.
- F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 notes, preliminary version, PDF dated 27 November 2026 (sha256 d648c5ba3222a3a83c709e99597c90722e4d0eeb8664133e7acf1324efe6c6a2), pp. 158–163 and 350–352.
