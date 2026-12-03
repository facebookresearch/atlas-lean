# Partially additive affine process

A stochastically continuous [affine process](affine-process-kst.md) is *partially additive* if for all $x \in D$ and $(t, u) \in \mathbb{R}_{\ge0} \times i\mathbb{R}^d$

$$
\mathbb E^x\bigl[e^{\langle X_t, u\rangle}\bigr] = e^{\langle x_J, u_J\rangle}\,\mathbb E^{(x_I, 0)}\bigl[e^{\langle X_t, u\rangle}\bigr] .
$$

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 4, Definition 4.1. Read in the publisher's free-to-read published version.
