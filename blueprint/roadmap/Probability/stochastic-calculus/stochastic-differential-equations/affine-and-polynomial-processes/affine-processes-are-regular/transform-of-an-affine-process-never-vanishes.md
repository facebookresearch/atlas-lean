# The transform of an affine process never vanishes

Let $X$ be a stochastically continuous [affine process](affine-process-kst.md) on $D = \mathbb{R}_{\ge0}^m \times \mathbb{R}^n$, with $\Phi$ and $\psi$
extended by the [extension lemma](extension-of-the-transform-to-q.md) to the set $\mathcal Q$. Then $\mathcal Q = \mathbb{R}_{\ge0} \times \mathcal U$, that is,
$\Phi(t, u) \ne 0$ for all $t \ge 0$ and $u \in \mathcal U$. Consequently there is a unique continuous $\phi : \mathbb{R}_{\ge0} \times \mathcal U \to \mathbb{C}$ with
$\phi(0, u) = 0$ and $\Phi = e^{\phi}$, and

$$
\mathbb E^x\bigl[e^{\langle X_t, u\rangle}\bigr] = \exp\bigl(\phi(t, u) + \langle x, \psi(t, u)\rangle\bigr) \qquad\text{for all } x \in D,\ t \ge 0,\ u \in \mathcal U .
$$

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)
- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)

## Proof depends on

- [Affine processes are regular](affine-processes-are-regular.md)
- [Semi-flow properties of the transform of an affine process](semi-flow-properties-of-the-transform.md)
- [Characterization of regular affine processes](../regular-affine-processes/characterization-of-regular-affine-processes.md)
- [Exponents of a regular affine process solve the generalized Riccati equations](../regular-affine-processes/exponents-of-a-regular-affine-process-solve-the-riccati-equations.md)

The source deduces $\mathcal Q = \mathbb{R}_{\ge0} \times \mathcal U$ from the results of Duffie, Filipović and Schachermayer (Ann. Appl. Probab. 13 (2003))
on regular affine processes, which apply because every stochastically continuous affine process is regular.
Those results are not linked from this page, and this step rests on them. Given
$\mathcal Q = \mathbb{R}_{\ge0} \times \mathcal U$, the logarithm follows: $\Phi$ is continuous and nowhere zero on the convex, hence simply connected, set
$\mathbb{R}_{\ge0} \times \mathcal U$, with $\Phi(0, u) = 1$, so it has a unique continuous logarithm vanishing at $t = 0$. The statement uses the continuous
logarithm normalized at $t = 0$, which the displayed formula needs.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 5, Remark 5.3. Read in the publisher's free-to-read published version.
