# Exact support recovery of a one-step ReLU sparse-autoencoder encoder

For nonnegative $s$-sparse codes with dynamic range $[c_{\min}, c_{\max}]$ over a $\mu$-incoherent dictionary satisfying $(2s - 1)\mu < c_{\min}/c_{\max}$, a single transposed ReLU encoder layer with bias $-\tau$ recovers the exact active feature support.

Let $d \ge 1$, $m \ge 2$, and $s \ge 1$, and let $D = [d_1, \dots, d_m] \in \mathbb{R}^{d \times m}$ have unit-norm columns with mutual coherence $\mu = \mu(D)$. Let $0 < c_{\min} \le c_{\max}$ and assume

$$
(2s - 1)\mu < \frac{c_{\min}}{c_{\max}}.
$$

Choose any threshold $\tau \in \mathbb{R}$ satisfying

$$
s\mu c_{\max} \le \tau < c_{\min} - (s - 1)\mu c_{\max}
$$

(which is a nonempty half-open interval because $(2s - 1)\mu c_{\max} < c_{\min}$). Define the one-step ReLU encoder $h(x) = \operatorname{ReLU}(D^\top x - \tau \mathbf{1})$.

Then for every $z \in \mathbb{R}_{\ge 0}^m$ with support $S = \{j : z_j > 0\}$ of size $|S| \le s$ such that $z_j \in [c_{\min}, c_{\max}]$ for all $j \in S$, the encoder recovers the exact support of $z$ from $x = Dz$:

$$
\{j \in \{1, \dots, m\} : h_j(Dz) > 0\} = S.
$$

**Proof.** For $i \in S$, $(D^\top D z)_i = z_i + \sum_{j \in S \setminus \{i\}} z_j \langle d_i, d_j \rangle \ge c_{\min} - (|S| - 1)\mu c_{\max} \ge c_{\min} - (s - 1)\mu c_{\max} > \tau$, so $h_i(Dz) > 0$. For $i \notin S$, $(D^\top D z)_i = \sum_{j \in S} z_j \langle d_i, d_j \rangle \le |S|\mu c_{\max} \le s\mu c_{\max} \le \tau$, so $h_i(Dz) = 0$.

## Depends on

- [Overcomplete sparse dictionary and sparse autoencoder model](sparse-autoencoder-and-dictionary-model.md)
- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)

## Proof depends on

- [Overcomplete sparse dictionary and sparse autoencoder model](sparse-autoencoder-and-dictionary-model.md)
- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)

## Sources

- S. Arora, R. Ge, and A. Moitra, *New algorithms for learning incoherent and overcomplete dictionaries*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 779–806, Section 4 (thresholding support recovery). <https://proceedings.mlr.press/v35/arora14.html>
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013, Chapter 5 (thresholding under mutual coherence). <https://doi.org/10.1007/978-0-8176-4948-7>
