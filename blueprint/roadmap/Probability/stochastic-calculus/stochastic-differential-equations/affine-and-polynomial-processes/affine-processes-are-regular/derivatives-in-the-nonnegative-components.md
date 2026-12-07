# Derivatives of the transform in the nonnegative components

Let $X$ be a stochastically continuous [affine process](affine-process-kst.md), with $\Phi$ and $\psi$ extended to $\mathcal Q$ by the
[extension lemma](extension-of-the-transform-to-q.md). For every $i \in I$ the partial derivatives $\partial\Phi(t, u)/\partial u_i$ and
$\partial\psi(t, u)/\partial u_i$ exist and are continuous on $(\mathbb{R}_{\ge0} \times \mathcal U^\circ) \cap \mathcal Q$.

## Depends on

- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Additivity and positive homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

On a compact subset $K$ of $\mathcal U^\circ$, $|\partial e^{\langle u, X_t\rangle}/\partial u_i|$ $= |X^i_t|\exp\langle\mathrm{Re}\,u, X_t\rangle$ is bounded uniformly in
$t$ and $u \in K$, so $\partial\mathbb E^x[e^{\langle X_t, u\rangle}]/\partial u_i$ exists and is continuous; on $\mathcal Q$ the extension lemma gives the stated
derivatives.
The difference quotients converge pointwise and are bounded by a constant $C$, while the linked dominated convergence theorem is stated for
$[0, \infty]$-valued functions. It applies to $C + \mathrm{Re}\,q_h$ and $C + \mathrm{Im}\,q_h$, which are measurable, take values in $[0, 2C]$ and
converge pointwise; additivity of the integral of nonnegative measurable functions turns $\int (C + \mathrm{Re}\,q_h) = C + \int \mathrm{Re}\,q_h$ into
convergence of $\int \mathrm{Re}\,q_h$, likewise for the imaginary part, and the complex integral is $\int \mathrm{Re}\,q + i\int \mathrm{Im}\,q$ by definition.
The bound on the difference quotients uses the mean value inequality, which is not linked from this page.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 2, Lemma 2.10 and its proof. Read in the publisher's free-to-read published version.
