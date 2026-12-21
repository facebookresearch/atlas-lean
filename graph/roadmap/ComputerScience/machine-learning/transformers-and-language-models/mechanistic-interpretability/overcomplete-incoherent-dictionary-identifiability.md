# Provable recovery of overcomplete incoherent dictionaries

Under the hypotheses below on the code law, its support moments and the number of samples, an overcomplete $\mu$-incoherent dictionary $D \in \mathbb{R}^{d \times m}$ with $m = O(d^2)$ can be recovered in polynomial time from random $s$-sparse samples via overlap clustering and alternating minimization, up to the sparsity bounds in items 1 and 2.

Let $d \ge 2$ and $d < m = O(d^2)$, let $D \in \mathbb{R}^{d \times m}$ be an overcomplete unit-column dictionary with mutual coherence $\mu(D) \le c_0 / \sqrt{d}$ and bounded spectral norm $\|D\|_2 \le O(\sqrt{m/d})$, and let $x_1, \dots, x_N \in \mathbb{R}^d$ be i.i.d. samples $x_\ell = D z_\ell$, where the codes $z_\ell$ are independent draws from one law in the [class $\Gamma$](overcomplete-dictionary-learning/sparse-coefficient-laws-and-support-moments.md) and each has exactly $s$ nonzero coordinates. Conditional on each full support, let the active entries be independent and centred. The class $\Gamma$ alone does not give this: it centres an entry only conditional on its own coordinate being active. The bounds below are for the regime of the cited theorems, in which $d$, $m$ and $s$ tend to infinity.

1. **Overlapping-average initialization and recovery (Arora, Ge, and Moitra, COLT 2014, Theorem 4).** In the growing regime and under the conditional centring above, let the code law have bounded $\ell$-wise support moments for a fixed integer $\ell \ge 3$ with $(\ell - 1)/(2\ell - 1) \ge 1/2 - \eta$. When $s \le c_1 \min(\sqrt{d} / \log d, m^{1/2 - \eta})$, with $c_1$ small enough depending on $\ell$, and $N$ is at least the sample count for $\ell$-wise moments in [Learning incoherent dictionaries from noiseless samples](overcomplete-dictionary-learning/learning-incoherent-dictionaries-from-noiseless-samples.md), then with high probability pairwise inner-product clustering recovers the dictionary up to columnwise $\ell_2$ error $O(1 / \log d)$ (and to arbitrary precision via iterative refinement) up to signed permutation.

2. **Local geometric convergence of alternating minimization (Agarwal, Anandkumar, Jain, and Netrapalli, SIAM J. Optim. 2016, Theorem 1).** Starting from a warm initialization $\hat{D}^{(0)}$ within columnwise $\ell_2$ error $O(1 / s^2)$ (under $s = O(d^{1/6})$ in the noiseless regime, or tighter incoherence), and under the code law and sample size of that theorem, alternating sparse decoding and least-squares dictionary updates converges geometrically to $D$ up to signed permutation.

## Expansion

A complete expansion breaks this frontier algorithm into concrete formal leaves:

1. **Co-occurrence graph separation lemma.** Show that under $\mu$-incoherence, in the growing regime and with active entries independent and centred conditional on each full support, with high probability over the codes, a pair of samples sharing exactly one active atom has inner product separated from that of disjoint-support pairs. An arbitrary overlap is not enough, since the contributions of two shared atoms can cancel.
2. **Neighborhood SVD recovery.** Prove that the top singular vector of a community of co-occurring samples estimates its shared dictionary atom within $O(1 / \log d)$.
3. **Local contraction of alternating minimization.** Prove that exact support recovery (via the one-step ReLU/thresholding theorem) followed by dictionary least-squares regression contracts columnwise error geometrically per iteration.

The following pages state the model, the accuracy criterion, support estimates and noiseless recovery bounds, and list open proof steps for spectral estimation and alternating updates:

- [Sparse coefficient laws and support moments for dictionary learning](overcomplete-dictionary-learning/sparse-coefficient-laws-and-support-moments.md)
- [Columnwise accuracy up to signs and permutation](overcomplete-dictionary-learning/columnwise-dictionary-accuracy.md)
- [Inner products of sparse samples with disjoint supports](overcomplete-dictionary-learning/inner-products-of-samples-with-disjoint-supports.md)
- [Large intersections under a three-wise support moment bound](overcomplete-dictionary-learning/large-intersections-of-sparse-supports.md)
- [Learning incoherent dictionaries from noiseless samples](overcomplete-dictionary-learning/learning-incoherent-dictionaries-from-noiseless-samples.md)
- [Spectral estimation and alternating updates for overcomplete dictionaries](overcomplete-dictionary-learning/spectral-estimation-and-alternating-dictionary-updates.md)

## Depends on

- [Exact support recovery of a one-step ReLU sparse-autoencoder encoder](relu-encoder-exact-support-recovery-under-incoherence.md)
- [Identifiability of overcomplete sparse dictionaries up to signed permutation](sparse-dictionary-uniqueness-up-to-signed-permutation.md)

## Proof depends on

- [Exact support recovery of a one-step ReLU sparse-autoencoder encoder](relu-encoder-exact-support-recovery-under-incoherence.md)
- [Identifiability of overcomplete sparse dictionaries up to signed permutation](sparse-dictionary-uniqueness-up-to-signed-permutation.md)

## Sources

- S. Arora, R. Ge, and A. Moitra, *New algorithms for learning incoherent and overcomplete dictionaries*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 779–806, Theorem 4. <https://proceedings.mlr.press/v35/arora14.html>
- A. Agarwal, A. Anandkumar, P. Jain, and P. Netrapalli, *Learning sparsely used overcomplete dictionaries via alternating minimization*, SIAM Journal on Optimization 26(4) (2016), 2775–2799, Theorem 1. <https://doi.org/10.1137/140979861>
