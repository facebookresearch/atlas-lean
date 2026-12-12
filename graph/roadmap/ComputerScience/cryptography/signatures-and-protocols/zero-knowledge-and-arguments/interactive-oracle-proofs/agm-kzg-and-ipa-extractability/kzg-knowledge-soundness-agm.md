# Knowledge soundness of KZG polynomial commitments in the AGM

In the algebraic group model over a prime-order bilinear group, KZG polynomial commitments are extractable against algebraic adversaries under the strong Diffie–Hellman (SDH) assumption.

Let $(\mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, e)$ be a prime-order bilinear group of order $p$ with generators $g_1, g_2$, and let $t \ge 1$. Consider the KZG polynomial commitment scheme with structured reference string

$$
\mathrm{srs} = \bigl(([1]_1, [\alpha]_1, \dots, [\alpha^t]_1),\, ([1]_2, [\alpha]_2)\bigr)
$$

for uniform $\alpha \leftarrow \mathbb{F}_p$.

**Theorem (Marlin, Theorem B.12).** In the algebraic group model, under the SDH assumption, KZG is extractable against algebraic adversaries: for every efficient algebraic adversary $\mathcal{A}$ outputting a commitment $C \in \mathbb{G}_1$ (with algebraic representation $\vec{c} = (c_0, \dots, c_t) \in \mathbb{F}_p^{t+1}$), an evaluation point $z \in \mathbb{F}_p$, a claimed value $y \in \mathbb{F}_p$, and an opening proof $w \in \mathbb{G}_1$, the extractor outputs the polynomial $f(X) = \sum_{i=0}^t c_i X^i$ of degree at most $t$, and the probability that KZG verification accepts while $f(z) \ne y$ is negligible.

## Depends on

- [The algebraic group model (AGM)](algebraic-group-model.md)
- [Security of KZG polynomial commitments](../../security-of-kzg-polynomial-commitments.md)
- [Polynomial commitment schemes](../../polynomial-commitment-schemes.md)
- [Knowledge soundness](../../knowledge-soundness.md)

## Proof depends on

- [The algebraic group model (AGM)](algebraic-group-model.md)
- [Security of KZG polynomial commitments](../../security-of-kzg-polynomial-commitments.md)
- [Polynomial commitment schemes](../../polynomial-commitment-schemes.md)

## Sources

- A. Kate, G. M. Zaverucha, and I. Goldberg, "Constant-Size Commitments to Polynomials and Their Applications", *ASIACRYPT 2010*, LNCS 6477, Section 3 ([DOI 10.1007/978-3-642-17373-8_11](https://doi.org/10.1007/978-3-642-17373-8_11)).
- A. Chiesa, Y. Hu, M. Maller, P. Mishra, N. Vesely, and N. Ward, "Marlin: Preprocessing zkSNARKs with Universal and Updatable SRS", *EUROCRYPT 2020*, LNCS 12105, Sections 2.2 and 2.5 ([DOI 10.1007/978-3-030-45721-1_26](https://doi.org/10.1007/978-3-030-45721-1_26)).
- G. Fuchsbauer, E. Kiltz, and J. Loss, "The Algebraic Group Model and its Applications", *CRYPTO 2018*, LNCS 10992 ([DOI 10.1007/978-3-319-96881-0_2](https://doi.org/10.1007/978-3-319-96881-0_2)).
