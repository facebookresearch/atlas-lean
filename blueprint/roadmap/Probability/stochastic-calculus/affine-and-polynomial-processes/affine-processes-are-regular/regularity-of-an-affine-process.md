# Regularity of an affine process

A stochastically continuous [affine process](affine-process-kst.md) with functions $\Phi$ and $\psi$, extended to the set $\mathcal Q$ as in the
[extension lemma](extension-of-the-transform-to-q.md), is *regular* if the derivatives

$$
F(u) = \frac{\partial}{\partial t}\Phi(t, u)\Big|_{t=0}, \qquad R(u) = \frac{\partial}{\partial t}\psi(t, u)\Big|_{t=0}
$$

exist and are continuous functions of $u \in \mathcal U$.

This notion is not the same as the regularity of Duffie, Filipović and Schachermayer, which asks for the right-hand derivative at $t = 0$
of the transform for all $u \in \mathbb{C}_-^m \times i\mathbb{R}^n$ with continuity at $u = 0$, and which differentiates $\phi = \log\Phi$ rather than $\Phi$
(Remark 2.8 of the source shows the two versions of $F$ agree where $\Phi = e^\phi$).

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)
- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 2, Definition 2.7 and Remark 2.8. Read in the publisher's free-to-read published version.
