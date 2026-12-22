# Knowledge soundness of Groth16 in the algebraic group model

In the algebraic group model over a prime-order symmetric bilinear group, Groth16 is knowledge sound for any degree-$d$ QAP under the $(2d - 1)$-discrete logarithm assumption.

Let $\mathcal{Q}$ be a QAP of degree $d \ge 1$ over $\mathbb{F}_p$, and consider the symmetric (Type-I) instantiation of Groth16 over a prime-order symmetric bilinear group $(\mathbb{G}, \mathbb{G}_T, e)$ of order $p$ satisfying the side condition $d^2 \le (p - 1)/8$. Set $q = 2 d - 1$.

**Theorem (Fuchsbauer–Kiltz–Loss, Theorem 7).** In the algebraic group model, there exists a straight-line extractor $\mathcal{E}$ reading the candidate witness $(a_{\ell+1}, \dots, a_m)$ directly from the algebraic representation matrix $P$ of an adversary's proof over the CRS. For every algebraic adversary $\mathcal{A}$ breaking knowledge soundness of Groth16, there exists an algebraic probabilistic polynomial-time reduction $\mathcal{B}$ against the $q$-discrete logarithm problem in $\mathbb{G}$ such that

$$
\mathrm{Adv}^{\mathrm{knwsnd}}_{\mathrm{Groth16}, \mathcal{Q}}(\mathcal{A}, \mathcal{E}) \le \frac{q^2}{p - 1} + 2 \cdot \mathrm{Adv}^{q\text{-}\mathrm{dlog}}_{\mathbb{G}}(\mathcal{B}),
$$

which yields a $(3, 1)$ reduction ($\le 3 \cdot \mathrm{Adv}^{q\text{-}\mathrm{dlog}}(\mathcal{B})$) whenever $\mathrm{Adv}^{q\text{-}\mathrm{dlog}}(\mathcal{B}) \ge q^2 / (p - 1)$.

## Proof sketch

Multiply out denominators in Groth16's CRS by $\gamma \delta$ so that every CRS entry is a multivariate polynomial in $(\alpha, \beta, \gamma, \delta, X)$ of total degree at most $q = 2 d - 1$. Form the formal verification polynomial $Q_P(\alpha, \beta, \gamma, \delta, X)$ from $\mathcal{A}$'s algebraic representation matrix $P$ (which has total degree at most $4 d - 2$). If $Q_P \equiv 0$ identically, Groth's affine NILP knowledge soundness (FKL Theorem 6) guarantees that $\mathcal{E}$ succeeds except with the affine error bounded by $q^2 / (p - 1)$. If $Q_P \not\equiv 0$ yet $Q_P$ vanishes at the secret point $(\alpha, \beta, \gamma, \delta, x)$, embedding a $q$-DLOG challenge into a random affine line through $(\alpha, \beta, \gamma, \delta, x)$ produces a nonzero univariate polynomial that factors to reveal the discrete logarithm with probability at least $(1 - q^2 / (p - 1)) \ge 1/2$ under $d^2 \le (p - 1)/8$, yielding the factor-$2$ coefficient on $\mathrm{Adv}^{q\text{-}\mathrm{dlog}}$.

## Depends on

- [Groth16 pairing-based preprocessing zk-SNARK](groth16-nizk-construction.md)
- [The algebraic group model (AGM)](../../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/interactive-oracle-proofs/agm-kzg-and-ipa-extractability/algebraic-group-model.md)
- [Knowledge soundness](../../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/knowledge-soundness.md)

## Proof depends on

- [Groth16 pairing-based preprocessing zk-SNARK](groth16-nizk-construction.md)
- [Laurent-polynomial separation in the Groth16 verification equation](groth16-qap-span-independence.md)
- [The algebraic group model (AGM)](../../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/interactive-oracle-proofs/agm-kzg-and-ipa-extractability/algebraic-group-model.md)
- [Knowledge soundness](../../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/knowledge-soundness.md)

## Sources

- G. Fuchsbauer, E. Kiltz, and J. Loss, "The Algebraic Group Model and its Applications", *CRYPTO 2018*, LNCS 10992, Section 7, Theorems 6 and 7 ([DOI 10.1007/978-3-319-96881-0_2](https://doi.org/10.1007/978-3-319-96881-0_2)).
- J. Groth, "On the Size of Pairing-Based Non-interactive Arguments", *EUROCRYPT 2016*, LNCS 9666, Theorem 1 ([DOI 10.1007/978-3-662-49896-5_11](https://doi.org/10.1007/978-3-662-49896-5_11)).
