# Linear probe error after population spectral contrastive learning

Let $X$ be the $N$ vertices of the population augmentation graph, with input law $P$ and augmentation laws $A$. Each natural input $z$ has a label $y(z)$ in $[r]=\{1,\ldots,r\}$, where $r\ge 1$ is an integer. Fix an integer $k$ with $2r\le k<N$. For $f:X\to\mathbb R^k$ and $B\in\mathbb R^{k\times r}$ define

$$
g_{f,B}(x)=\arg\max_{i\in[r]}(f(x)^\top B)_i,\qquad
\bar g_{f,B}(z)=\arg\max_{i\in[r]}\Pr_{x\sim A(\cdot\mid z)}[g_{f,B}(x)=i].
$$

Break ties arbitrarily. The linear probe error is the smallest error on natural inputs after this vote over augmentations:

$$
\mathcal E(f)=\min_{B\in\mathbb R^{k\times r}}\Pr_{z\sim P}[\bar g_{f,B}(z)\ne y(z)].
$$

Put $m=\lfloor k/2\rfloor$ and take $m\ge 2$ so the sparsest partition value $\rho_m$ is defined. Suppose $\rho_m>0$. Assume that for some $\alpha>0$ there is a classifier $h:X\to[r]$ with

$$
\Pr_{z\sim P,\,x\sim A(\cdot\mid z)}[h(x)\ne y(z)]\le\alpha.
$$

Let $\mathcal F$ be a class of maps $X\to\mathbb R^k$ containing at least one minimizer of $\mathcal L$ over **all** such maps. There is a universal constant $C>0$ such that every minimizer $f^*$ of $\mathcal L$ over $\mathcal F$ satisfies

$$
\mathcal E(f^*)\le C\,\frac{\alpha\log k}{\rho_m^2}.
$$

The bound gives no estimate at $\rho_m=0$.

## Expansion

- Give the linear probe error $\mathcal E(f)$ its own definition page, linked from this theorem and from the finite-sample bounds.
- Link the proof results the supplement uses as pages from settled sources: the higher-order Cheeger inequality for partitions (Lemma C.4, which the supplement credits to Proposition 1.2 of Louis and Makarychev, SODA 2014) and the bound for the projection onto the first eigenvectors of the normalized Laplacian (Lemma C.6). The label disagreement bound (Lemma C.5) and the energy of a class indicator (Claim C.7) are the remaining steps of the proof in §§C.2–C.4.
- The characterization of all minimizers, ties included, comes from the minimizer page, which needs its own equality case first.

## Depends on

- [Population augmentation graph](population-augmentation-graph.md)
- [Population spectral contrastive loss](population-spectral-contrastive-loss.md)
- [Sparsest partition of the population augmentation graph](augmentation-graph-partition-conductance.md)

## Proof depends on

- [Global minimizers of the spectral contrastive loss](spectral-contrastive-minimizers.md)
- [Normalized](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized.md)
- [Normalized quadratic](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-quadratic.md)
- [Normalized rayleigh eq](../../../../GraphTheory/algebraic-graph-theory/part-02/laplacian-scores-of-weighted-graph-signals/normalized-rayleigh-eq.md)

## Sources

- J. Z. HaoChen, C. Wei, A. Gaidon and T. Ma, [*Provable Guarantees for Self-Supervised Deep Learning with Spectral Contrastive Loss*](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Paper.pdf), Advances in Neural Information Processing Systems 34 (2021), §3, equation (1), p. 4 (probe); §3.3, Definition 3.4, Assumptions 3.5 and 3.6 and Theorem 3.7, pp. 6–7 (population guarantee).
- HaoChen et al., [NeurIPS 2021 supplement](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Supplemental.zip), `supp/main.pdf`, §§C.2–C.4, pp. 15–20, in particular the final bound in §C.3 on p. 17 (one logarithm) and Lemma C.6 (the range $k<N$).
