# Provable recovery of overcomplete incoherent dictionaries

An overcomplete $\mu$-incoherent dictionary $D \in \mathbb{R}^{d \times m}$ with $m = O(d^2)$ can be recovered in polynomial time from random $s$-sparse samples via overlap clustering and alternating minimization up to sparsity $s = O(\sqrt{d} / \log d)$.

Let $d \ge 2$ and $d < m = O(d^2)$, let $D \in \mathbb{R}^{d \times m}$ be an overcomplete unit-column dictionary with mutual coherence $\mu(D) \le c_0 / \sqrt{d}$ and bounded spectral norm $\|D\|_2 \le O(\sqrt{m/d})$, and let $x_1, \dots, x_N \in \mathbb{R}^d$ be i.i.d. samples $x_\ell = D z_\ell$ from a bounded-magnitude $s$-sparse generative model.

1. **Overlapping-average initialization and recovery (Arora, Ge, and Moitra, COLT 2014, Theorems 1–2).** When $s \le c_1 \min(\sqrt{d} / \log d, m^{1/2 - \eta})$ and $N = \operatorname{poly}(m, d)$, pairwise inner-product clustering recovers the dictionary up to columnwise $\ell_2$ error $O(1 / \log d)$ (and to arbitrary precision via iterative refinement) up to signed permutation.

2. **Local geometric convergence of alternating minimization (Agarwal, Anandkumar, Jain, and Netrapalli, SIAM J. Optim. 2016, Theorem 1).** Starting from a warm initialization $\hat{D}^{(0)}$ within columnwise $\ell_2$ error $O(1 / s^2)$ (under $s = O(d^{1/6})$ in the noiseless regime, or tighter incoherence), alternating sparse decoding and least-squares dictionary updates converges geometrically to $D$ up to signed permutation.

## Expansion

A complete expansion breaks this frontier algorithm into concrete formal leaves:

1. **Co-occurrence graph separation lemma.** Show that sample pairs sharing an active atom have inner product separated from disjoint-support pairs under $\mu$-incoherence.
2. **Neighborhood SVD recovery.** Prove that the top singular vector of a community of co-occurring samples estimates its shared dictionary atom within $O(1 / \log d)$.
3. **Local contraction of alternating minimization.** Prove that exact support recovery (via the one-step ReLU/thresholding theorem) followed by dictionary least-squares regression contracts columnwise error geometrically per iteration.

## Depends on

- [Exact support recovery of a one-step ReLU sparse-autoencoder encoder](relu-encoder-exact-support-recovery-under-incoherence.md)
- [Identifiability of overcomplete sparse dictionaries up to signed permutation](sparse-dictionary-uniqueness-up-to-signed-permutation.md)

## Proof depends on

- [Exact support recovery of a one-step ReLU sparse-autoencoder encoder](relu-encoder-exact-support-recovery-under-incoherence.md)
- [Identifiability of overcomplete sparse dictionaries up to signed permutation](sparse-dictionary-uniqueness-up-to-signed-permutation.md)

## Sources

- S. Arora, R. Ge, and A. Moitra, *New algorithms for learning incoherent and overcomplete dictionaries*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 779–806, Theorems 1–2. <https://proceedings.mlr.press/v35/arora14.html>
- A. Agarwal, A. Anandkumar, P. Jain, and P. Netrapalli, *Learning sparsely used overcomplete dictionaries via alternating minimization*, SIAM Journal on Optimization 26(4) (2016), 2775–2799, Theorem 1. <https://doi.org/10.1137/140979861>
