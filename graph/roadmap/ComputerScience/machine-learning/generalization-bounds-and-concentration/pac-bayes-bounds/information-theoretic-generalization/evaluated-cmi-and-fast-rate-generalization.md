# Evaluated CMI and fast-rate generalization in the interpolating regime

Replacing the hypothesis $W$ in CMI by its loss evaluations on the supersample never loosens the bound by data processing and yields a fast $O(\mathrm{eCMI}/n)$ rate when empirical risk vanishes.

In the supersample setup $(\tilde{Z}, U, W = \mathcal{A}(\tilde{Z}_U))$ with loss $\ell : \mathcal{W} \times \mathcal{Z} \to [0, 1]$, define the $n \times 2$ **loss-evaluation array** $\Lambda \in [0, 1]^{n \times 2}$ by $\Lambda_{i, b} = \ell(W, \tilde{Z}_{i, b})$, and define the **evaluated conditional mutual information** (Steinke and Zakynthinou, Definition 6.6)

$$
\mathrm{eCMI}_\mu(\mathcal{A}) = I(\Lambda; U \mid \tilde{Z}) \le \mathrm{CMI}_\mu(\mathcal{A}).
$$

1. **Per-sample evaluated CMI bound (Harutyunyan et al., Theorem 3.1).** Instantiating the prediction-level $f$-CMI bound of Theorem 3.1 with examples as inputs, loss values $\Lambda_i = (\Lambda_{i, 0}, \Lambda_{i, 1})$ as outputs, and the identity outer loss gives (writing $I_{\tilde{Z}}$ for disintegrated mutual information conditioned on $\tilde{Z}$):

    $$
    \bigl|\operatorname{gen}(\mu, \mathcal{A})\bigr| \le \frac{1}{n} \sum_{i=1}^{n} \mathbb{E}_{\tilde{Z}}\!\left[\sqrt{2 \, I_{\tilde{Z}}(\Lambda_i; U_i)}\right] \le \sqrt{\frac{2}{n} \, \mathrm{eCMI}_\mu(\mathcal{A})}.
    $$

2. **Fast rate in the interpolating regime (Steinke and Zakynthinou, Theorem 6.7(iii) and Theorem 5.8).** For any $[0, 1]$-valued loss:
   - in general, $\mathbb{E}[L_\mu] \le 2\mathbb{E}[L_S] + \frac{3}{n}\mathrm{CMI}$ (Theorem 5.8);
   - in the exact interpolating case $L_S(W) = 0$ almost surely, the evaluated CMI controls population risk at the fast rate (Theorem 6.7(iii))

    $$
    \mathbb{E}[L_\mu(W)] \le \frac{3}{2 n} \, \mathrm{eCMI}_\mu(\mathcal{A}).
    $$

## Depends on

- [Conditional information from marginal kernels](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/conditional-information-from-marginal-kernels.md)
- [Conditional mutual information (CMI) of a learning algorithm](conditional-mutual-information-of-algorithm.md)
- [Steinke–Zakynthinou CMI generalization bound](cmi-generalization-bound.md)

## Proof depends on

- [Conditional information from marginal kernels](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/conditional-information-from-marginal-kernels.md)
- [Conditional mutual information (CMI) of a learning algorithm](conditional-mutual-information-of-algorithm.md)
- [Steinke–Zakynthinou CMI generalization bound](cmi-generalization-bound.md)
- [Information-theoretic decoupling lemma via Donsker–Varadhan](decoupling-lemma-via-donsker-varadhan.md)

## Sources

- T. Steinke and L. Zakynthinou, *Reasoning about generalization via conditional mutual information*, Proceedings of the 33rd Conference on Learning Theory (COLT 2020), PMLR 125, 3437–3456, Definition 6.6, Theorem 5.8, and Theorem 6.7. <https://proceedings.mlr.press/v125/steinke20a.html>
- H. Harutyunyan, M. Raginsky, G. Ver Steeg, and A. Galstyan, *Information-theoretic generalization bounds for black-box learning algorithms*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), Theorem 3.1. <https://proceedings.neurips.cc/paper_files/paper/2021/hash/cf0d02ec99e61a64137b8a2c3b03e030-Abstract.html>
