# Latent classes for contrastive sampling

Let $\rho$ be a probability law on a space $\mathcal C$ of classes. Each class $c$ has a probability law $\mathcal D_c$ on the same input space $\mathcal X$. These laws may overlap. The sampling notation assumes that $c\mapsto\mathcal D_c(A)$ is measurable for each measurable input set $A$ and that equality of two classes is a measurable event.

For a contrastive triple $(x,x^+,x^-)$, draw $c^+,c^-$ independently from $\rho$. Given those classes, draw the three inputs independently, $x$ and $x^+$ from $\mathcal D_{c^+}$ and $x^-$ from $\mathcal D_{c^-}$. The class collision probability is

$$
\tau=\Pr_{(c^+,c^-)\sim\rho^2}(c^+=c^-).
$$

For a binary task, require $\tau<1$ and take the unordered pair $T=\{c^+,c^-\}$ under the class draw conditioned on $c^+\ne c^-$. Within $T$, draw the label $y$ uniformly from its two classes, then draw the input from $\mathcal D_y$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

None.

## Sources

- N. Saunshi, O. Plevrakis, S. Arora, M. Khodak and H. Khandeparkar, [*A Theoretical Analysis of Contrastive Unsupervised Representation Learning*](https://proceedings.mlr.press/v97/saunshi19a.html), ICML 2019, PMLR 97, §2, equations (1) to (3) and Definition 2.2, and §4.1, definition of $\tau$ before Theorem 4.1.
