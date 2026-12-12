# Aharonov–Regev theorem: GapSVP with approximation factor √n lies in NP ∩ coNP

Approximating the shortest nonzero vector in an $n$-dimensional Euclidean lattice within factor $\sqrt{n}$ lies in $\mathsf{NP} \cap \mathsf{coNP}$, showing that $\mathrm{GapSVP}_{\sqrt{n}}$ cannot be $\mathsf{NP}$-hard under polynomial-time Karp reductions unless $\mathsf{NP} = \mathsf{coNP}$.

**Theorem (Aharonov and Regev, 2005).** Let $\mathrm{GapSVP}_{\gamma}$ be the promise problem of deciding, given a basis $B \in \mathbb{Q}^{n \times n}$ of a full-rank lattice $L = \mathcal{L}(B) \subset \mathbb{R}^n$ and a threshold $d > 0$, whether $\lambda_1(L) \le d$ (YES) or $\lambda_1(L) > \gamma \cdot d$ (NO). Then for $\gamma(n) = c\sqrt{n}$ (for a universal constant $c > 0$, and also for $\mathrm{GapCVP}_{c\sqrt{n}}$):

$$
\mathrm{GapSVP}_{c\sqrt{n}} \in \mathsf{NP} \cap \mathsf{coNP} \qquad \text{and} \qquad \mathrm{GapCVP}_{c\sqrt{n}} \in \mathsf{NP} \cap \mathsf{coNP}.
$$

## Depends on

- [Approximate lattice problems GapSVP and SIVP](../../isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/gapsvp-and-sivp.md)

## Proof depends on

- [Dual lattice](../lattice-gaussians-and-smoothing-parameter/dual-lattice.md)
- [Banaszczyk's shifted Gaussian tail bound](../lattice-gaussians-and-smoothing-parameter/banaszczyk-shifted-gaussian-tail.md)

## Expansion

Formalize dual lattices $L^*$, the periodic Gaussian function $f_L(x) = \sum_{v \in L} \exp(-\pi \|x - v\|^2)$, and its Fourier expansion via the Poisson summation formula $\widehat{f}_L(w) = \det(L^*) \exp(-\pi \|w\|^2)$ for $w \in L^*$. Prove the Aharonov–Regev $\mathsf{coNP}$ verifier for $\lambda_1(L) > c\sqrt{n}$: Merlin provides $N = \mathrm{poly}(n)$ short dual lattice vectors $w_1, \dots, w_N \in L^*$ (drawn from the discrete Gaussian $D_{L^*, 1}$), and the verifier checks that the empirical trigonometric polynomial $\tilde{f}(x) = \frac{1}{N} \sum_{j=1}^N \cos(2\pi \langle w_j, x \rangle)$ is close to $f_L(x)$ using Hoeffding bounds and Banaszczyk's Gaussian tail inequality. Show that if $\lambda_1(L) > c\sqrt{n}$ a short dual sample witnesses $f_L(x) \approx 1$ near $0$ and tiny away from $L$, whereas if $\lambda_1(L) \le 1$ no dual sample can pass the verifier.

## Sources

- D. Aharonov and O. Regev, "Lattice problems in NP ∩ coNP", *Journal of the ACM* 52(5) (2005), 749–765 (conference version: *FOCS 2004*, 362–371).
