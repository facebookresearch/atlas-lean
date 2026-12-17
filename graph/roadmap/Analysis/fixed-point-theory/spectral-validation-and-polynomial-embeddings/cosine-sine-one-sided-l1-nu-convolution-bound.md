# Convolution bound for cosine and sine coefficient sequences

When one-sided coefficient sequences of cosine or sine series are extended to negative indices and convolved, the one-sided part of the product is controlled in the one-sided weighted norm with constant $4$.

Fix a real weight $\nu \ge 1$. Let $\ell^1_{\nu,+}$ be the space of real sequences $c = (c_k)_{k \ge 0}$ with

$$
\|c\|_{\nu,+} := \sum_{k \ge 0} |c_k| \, \nu^{k} < \infty .
$$

**Lemma (Lessard–Mireles James–Ransford 2016, Section 2.3; Lemma 2 and Remark 5 of the author manuscript).** Let $a_1, a_2 \in \ell^1_{\nu,+}$, and let $\tilde{a}_1 = ((\tilde{a}_1)_k)_{k \in \mathbb{Z}}$ and $\tilde{a}_2 = ((\tilde{a}_2)_k)_{k \in \mathbb{Z}}$ be any bi-infinite real sequences with

$$
(\tilde{a}_j)_k = (a_j)_k \quad \text{and} \quad |(\tilde{a}_j)_{-k}| = |(a_j)_k| \qquad (j = 1, 2, \; k \ge 0).
$$

Let $\tilde{a}_1 * \tilde{a}_2$ be their discrete convolution, $(\tilde{a}_1 * \tilde{a}_2)_k = \sum_{k_1 + k_2 = k,\, k_1, k_2 \in \mathbb{Z}} (\tilde{a}_1)_{k_1} (\tilde{a}_2)_{k_2}$. Then the one-sided sequence $((\tilde{a}_1 * \tilde{a}_2)_k)_{k \ge 0}$ lies in $\ell^1_{\nu,+}$ and

$$
\big\| ((\tilde{a}_1 * \tilde{a}_2)_k)_{k \ge 0} \big\|_{\nu,+} \le 4 \, \|a_1\|_{\nu,+} \, \|a_2\|_{\nu,+} .
$$

The hypothesis holds for the cosine extension $b_{-k} := b_k$ and for the sine extension $b_{-k} := -b_k$ of a sequence $b \in \ell^1_{\nu,+}$ (the sine extension requires $b_0 = 0$), in any combination of the two factors, so the bound applies to every product of cosine and sine series.

## Depends on

- [Weighted Fourier convolution algebra and analyticity on strips](weighted-fourier-l1-nu-algebra-and-strips.md)

## Proof depends on

None.

## Sources

- J.-P. Lessard, J. D. Mireles James, and J. Ransford, *Automatic differentiation for Fourier series and the radii polynomial approach*, Physica D 334 (2016), 174–186, Section 2.3, the space $\ell^1_\nu$ of one-sided sequences, with Lemma 2 (Eq. (2.12)) and Remark 5 as numbered in the author manuscript, [DOI:10.1016/j.physd.2016.02.007](https://doi.org/10.1016/j.physd.2016.02.007).
