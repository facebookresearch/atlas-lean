# The real-valued components of the exponent are linear

Let $X$ be a stochastically continuous [affine process](affine-process-kst.md), with $\psi$ extended to $\mathcal Q$ by the
[extension lemma](extension-of-the-transform-to-q.md). Then there is a real $n \times n$ matrix $\beta$ such that $\psi_J(t, u) = e^{t\beta}u_J$ for all
$(t, u) \in \mathcal Q$.

## Depends on

- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)

## Proof depends on

- [Linear form of the exponent on coordinate subspaces](linear-form-of-psi-on-coordinate-subspaces.md)
- [Semi-flow properties of the transform of an affine process](semi-flow-properties-of-the-transform.md)
- [Schwarz reflection principle](../../../../../Analysis/complex-analysis/cauchy-theory/schwarz-reflection.md)

The source extends the linear form from small imaginary arguments to $\mathcal Q$ by the Schwarz reflection principle and the identity
theorem for analytic functions, iterates the semi-flow property, and concludes from the continuous solutions of the matrix Cauchy
equation $\Xi(t+s) = \Xi(t)\Xi(s)$, $\Xi(0) = \mathrm{id}$, that $\Xi(t) = e^{t\beta}$. The identity theorem and the matrix Cauchy equation are not linked from this page.

## Expansion

- Formalize and link the intermediate proof lemmas noted in the proof outline / proof notes above before treating this theorem as ready.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 3, Proposition 3.3 and its proof. Read in the publisher's free-to-read published version.
