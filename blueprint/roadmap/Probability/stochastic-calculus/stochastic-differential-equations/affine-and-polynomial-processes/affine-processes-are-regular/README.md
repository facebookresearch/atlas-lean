# Affine processes are regular

Every stochastically continuous affine process on $D = \mathbb{R}_{\ge0}^m \times \mathbb{R}^n$ is regular: the functions $\Phi(t, u)$ and $\psi(t, u)$ in
$\mathbb E^x[e^{\langle X_t, u\rangle}]$ $= \Phi(t, u)\exp\langle x, \psi(t, u)\rangle$ are differentiable in $t$ at $0$, with derivatives continuous in $u$. The
proof shows on the way that such a process is a Feller process, that the exponent is linear in the real-valued components, and that
partially additive affine processes are regular.

## Idea

Duffie, Filipović and Schachermayer characterized regular affine processes by admissible parameters and generalized Riccati equations,
but assumed regularity. Keller-Ressel, Schachermayer and Teichmann remove that assumption: the semi-flow equations satisfied by $\Phi$ and
$\psi$ force differentiability, much as continuous solutions of Cauchy's functional equation are exponentials, and a moving-frame
transformation reduces the general case to the partially additive one.

## Statements

- [Affine processes are regular](affine-processes-are-regular.md)
- [Affine process with a possibly vanishing transform](affine-process-kst.md)
- [Product identity for the transform of an affine process on the closed half-space](product-identity-of-the-transform-on-the-closed-half-space.md)
- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)
- [Regularity of an affine process](regularity-of-an-affine-process.md)
- [Semi-flow properties of the transform of an affine process](semi-flow-properties-of-the-transform.md)
- [Derivatives of the transform in the nonnegative components](derivatives-in-the-nonnegative-components.md)
- [An inequality for positive definite functions](positive-definite-function-inequality.md)
- [Linear form of the exponent on coordinate subspaces](linear-form-of-psi-on-coordinate-subspaces.md)
- [The real-valued components of the exponent are linear](real-components-of-the-exponent-are-linear.md)
- [The exponent maps the interior of the domain into itself](exponent-preserves-the-interior.md)
- [Affine processes are Feller processes](affine-processes-are-feller.md)
- [Partially additive affine process](partially-additive-affine-process.md)
- [A criterion for partial additivity](criterion-for-partial-additivity.md)
- [Partially additive affine processes are regular](partially-additive-affine-processes-are-regular.md): the special case to which the proof reduces the general case
- [The transform of an affine process never vanishes](transform-of-an-affine-process-never-vanishes.md)

## Background

- [Regular affine processes](../regular-affine-processes/README.md)

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Sections 2–5 (Definitions 2.1, 2.7 and 4.1, Lemmas 2.5, 2.10, 3.1, 3.2 and 4.2, Propositions 2.9, 3.3 and 3.4, Theorems 3.5, 4.3 and 5.1). Read in the publisher's free-to-read published version.
