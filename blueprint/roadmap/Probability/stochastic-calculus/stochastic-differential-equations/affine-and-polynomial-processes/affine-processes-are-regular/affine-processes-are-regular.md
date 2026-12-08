# Affine processes are regular

Every stochastically continuous [affine process](affine-process-kst.md) on $D = \mathbb{R}_{\ge0}^m \times \mathbb{R}^n$ is
[regular](regularity-of-an-affine-process.md).

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)
- [Regularity of an affine process](regularity-of-an-affine-process.md)

## Proof depends on

- [Affine processes are Feller processes](affine-processes-are-feller.md)
- [The real-valued components of the exponent are linear](real-components-of-the-exponent-are-linear.md)
- [Partially additive affine processes are regular](partially-additive-affine-processes-are-regular.md)
- [Admissible parameters of an affine process](../regular-affine-processes/admissible-parameters-of-an-affine-process.md)
- [Characterization of regular affine processes](../regular-affine-processes/characterization-of-regular-affine-processes.md)
- [Discounted transform of a regular affine process by enlarging the state space](../regular-affine-processes/discounted-transform-by-enlarging-the-state-space.md)

The source takes a càdlàg version of the Feller process, which exists by a standard result it cites (its reference [13]), and transforms
it path by path into $Z_t = X_t - K^\top\int_0^tX_s\,ds$ with $K = \mathrm{diag}(\mathrm{id}_m, \beta)$ (the moving frame). It shows by Riemann sums and
dominated convergence for conditional expectations (the integrands have modulus $1$, as $u \in i\mathbb{R}^d$) that $Z$ is a stochastically continuous, partially additive affine process, hence regular, and identifies the law of
$X$ with that of the regular affine process given by the [admissible parameters](../regular-affine-processes/admissible-parameters-of-an-affine-process.md) of $Z$ shifted by $K$, using Theorem 2.7 and
Proposition 11.2 of Duffie, Filipović and Schachermayer (Ann. Appl. Probab. 13 (2003)), both linked above as statement pages. The proof also uses the existence of a càdlàg
version and dominated convergence for conditional expectations, which are not linked from this page. A proof also needs an argument that the limit of the Riemann-sum
expectations $p(N - 1; t, u)\exp\langle X_s, q(N - 1; t, u)\rangle$ determines $p(N - 1; t, u)$ and $q(N - 1; t, u)$ separately, so that both factors converge.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 5, Theorem 5.1 and its proof. Read in the publisher's free-to-read published version.
