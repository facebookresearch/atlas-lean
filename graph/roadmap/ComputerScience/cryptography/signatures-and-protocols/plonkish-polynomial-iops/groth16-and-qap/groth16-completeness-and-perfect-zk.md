# Completeness and perfect zero knowledge of Groth16

Groth16 achieves perfect completeness for every valid QAP witness and perfect zero knowledge via a trapdoor simulator that generates identically distributed three-element proofs without the witness.

Let $\mathcal{Q} = (\mathbb{F}_p, \ell, \{u_i, v_i, w_i\}_{i=0}^m, Z)$ be a QAP over a Type-III bilinear group of prime order $p$, and let $\sigma$ be an honest Groth16 reference string with trapdoor $\tau = (\alpha, \beta, \gamma, \delta, x)$ satisfying $\alpha, \beta, \gamma, \delta \in \mathbb{F}_p^\times$.

1. (*Perfect completeness*) For every valid pair $(a_{\mathrm{pub}}, a_{\mathrm{wit}}) \in \mathcal{R}_{\mathcal{Q}}$ and every $(r, s) \in \mathbb{F}_p^2$, the proof $\pi = ([A]_1, [B]_2, [C]_1)$ produced by $\mathsf{Prove}$ satisfies the verification equation with probability $1$.
2. (*Perfect zero knowledge*) The simulator $\mathsf{Sim}(\tau, a_{\mathrm{pub}})$ that samples uniform independent $A, B \leftarrow \mathbb{F}_p$ and sets

$$
C = \frac{1}{\delta}\left(A B - \alpha \beta - \sum_{i=0}^\ell a_i (\beta u_i(x) + \alpha v_i(x) + w_i(x))\right)
$$

outputs $([A]_1, [B]_2, [C]_1)$ with the exact same probability distribution as $\mathsf{Prove}(\sigma, a_{\mathrm{pub}}, a_{\mathrm{wit}})$ for every valid witness $a_{\mathrm{wit}}$.

## Proof sketch

Expanding $A B$ directly gives

$$
A B = \alpha\beta + \sum_{i=0}^m a_i(\beta u_i(x) + \alpha v_i(x)) + \left(\sum_{i=0}^m a_i u_i(x)\right)\left(\sum_{i=0}^m a_i v_i(x)\right) + (A s + B r - r s \delta)\delta.
$$

Substituting the QAP identity $(\sum a_i u_i)(\sum a_i v_i) = \sum a_i w_i + h Z$ at $x$ yields

$$
A B = \alpha\beta + \sum_{i=0}^\ell a_i \gamma \mathrm{IC}_i + C \delta,
$$

proving completeness. For perfect zero knowledge, because $\delta \ne 0$ and $(r, s) \in \mathbb{F}_p^2$ are uniform and independent, $(A, B)$ are uniform and independent on $\mathbb{F}_p^2$ in a real proof; for any fixed $(A, B)$, the verification equation determines $C$ uniquely since $\delta \ne 0$, so real and simulated proofs have identical distributions.

## Depends on

- [Groth16 pairing-based preprocessing zk-SNARK](groth16-nizk-construction.md)
- [Zero-knowledge interactive proofs](../../zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/zero-knowledge-interactive-proofs.md)

## Proof depends on

- [Groth16 pairing-based preprocessing zk-SNARK](groth16-nizk-construction.md)
- [Quadratic arithmetic programs (QAP)](quadratic-arithmetic-program.md)

## Sources

- J. Groth, "On the Size of Pairing-Based Non-interactive Arguments", *EUROCRYPT 2016*, LNCS 9666, Theorem 1 ([DOI 10.1007/978-3-662-49896-5_11](https://doi.org/10.1007/978-3-662-49896-5_11)).
