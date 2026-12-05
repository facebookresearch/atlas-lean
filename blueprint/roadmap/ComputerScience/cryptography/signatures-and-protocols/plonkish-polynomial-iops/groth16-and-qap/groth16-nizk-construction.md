# Groth16 pairing-based preprocessing zk-SNARK

Groth16 is a preprocessing zk-SNARK for quadratic arithmetic programs over an asymmetric bilinear group whose proofs consist of three group elements verified by a single three-pairing equation.

Let $(\mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, e, g_1, g_2)$ be a Type-III bilinear group of prime order $p$, written additively as $[a]_1 = g_1^a$, $[b]_2 = g_2^b$, $[c]_T = e(g_1, g_2)^c$, and let $\mathcal{Q} = (\mathbb{F}_p, \ell, \{u_i, v_i, w_i\}_{i=0}^m, Z)$ be a degree-$d$ QAP. The *Groth16 zk-SNARK* consists of three algorithms:

- $\mathsf{Setup}(\mathcal{Q})$: sample uniform trapdoor scalars $\alpha, \beta, \gamma, \delta \leftarrow \mathbb{F}_p^\times$ and $x \leftarrow \mathbb{F}_p$ (requiring $Z(x) \ne 0$ for simulation/extraction). Publish the structured reference string $\sigma = (\sigma_1, \sigma_2)$ containing $[\alpha]_1, [\beta]_1, [\delta]_1, \{[x^j]_1\}_{j=0}^{d-1}$, the public-input elements $[\mathrm{IC}_i]_1$ for $0 \le i \le \ell$ encoding $\gamma^{-1}(\beta u_i(x) + \alpha v_i(x) + w_i(x))$, the witness elements $[\delta^{-1}(\beta u_i(x) + \alpha v_i(x) + w_i(x))]_1$ for $\ell < i \le m$, the quotient elements $[\delta^{-1} x^j Z(x)]_1$ for $0 \le j \le d - 2$, and in $\mathbb{G}_2$: $[\beta]_2, [\gamma]_2, [\delta]_2, \{[x^j]_2\}_{j=0}^{d-1}$.
- $\mathsf{Prove}(\sigma, a_{\mathrm{pub}}, a_{\mathrm{wit}})$: compute $h(X)$ from the QAP divisibility identity, sample uniform $r, s \leftarrow \mathbb{F}_p$, and output $\pi = ([A]_1, [B]_2, [C]_1)$ where

$$
A = \alpha + \sum_{i=0}^m a_i u_i(x) + r \delta, \qquad B = \beta + \sum_{i=0}^m a_i v_i(x) + s \delta,
$$

$$
C = \frac{1}{\delta}\left(\sum_{i=\ell+1}^m a_i(\beta u_i(x) + \alpha v_i(x) + w_i(x)) + h(x) Z(x)\right) + A s + B r - r s \delta.
$$

- $\mathsf{Verify}(\sigma, a_{\mathrm{pub}}, \pi)$: accept if and only if

$$
e([A]_1, [B]_2) = e([\alpha]_1, [\beta]_2) \cdot e\left(\sum_{i=0}^\ell a_i [\mathrm{IC}_i]_1,\, [\gamma]_2\right) \cdot e([C]_1, [\delta]_2).
$$

The *symmetric (Type-I) specialization* sets $\mathbb{G}_1 = \mathbb{G}_2 = \mathbb{G}$ with a single generator $g$, combining $\sigma_1$ and $\sigma_2$ into one SRS over $\mathbb{G}$.

## Depends on

- [Quadratic arithmetic programs (QAP)](quadratic-arithmetic-program.md)
- [Bilinear groups](../../../public-key/advanced-encryption-and-pairings/bilinear-groups.md)
- [Succinct arguments and SNARKs](../../zero-knowledge-and-arguments/succinct-arguments-and-snarks.md)

## Proof depends on

- [Quadratic arithmetic programs (QAP)](quadratic-arithmetic-program.md)
- [Bilinear groups](../../../public-key/advanced-encryption-and-pairings/bilinear-groups.md)
- [Succinct arguments and SNARKs](../../zero-knowledge-and-arguments/succinct-arguments-and-snarks.md)

## Sources

- J. Groth, "On the Size of Pairing-Based Non-interactive Arguments", *EUROCRYPT 2016*, LNCS 9666, Section 3.2 ([DOI 10.1007/978-3-662-49896-5_11](https://doi.org/10.1007/978-3-662-49896-5_11)).
