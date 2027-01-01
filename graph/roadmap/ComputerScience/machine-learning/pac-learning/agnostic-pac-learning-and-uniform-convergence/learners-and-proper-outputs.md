# Learners and proper outputs for a general loss

Let $Z$ be the space of examples, $H$ the class of hypotheses being compared and
$H' \supseteq H$ the set of possible outputs. A deterministic learner $A$ assigns a
hypothesis to each ordered sample: for each integer $m \ge 1$ it has a map
$A_m : Z^m \to H'$. Repeated examples are allowed. Write $A(S)=A_m(S)$ when
$S$ has length $m$.

The learner is **proper** for $H$ if $A_m(S) \in H$ for every $m$ and $S$.
In representation-independent learning the output may lie outside $H$; the loss
used to evaluate it must then be defined on $H' \times Z$, with
$z \mapsto \ell(h,z)$ measurable for every possible output $h \in H'$.

When $Z$ and $H'$ carry $\sigma$-algebras, a **measurable learner** has each
$A_m$ measurable from the product $\sigma$-algebra on $Z^m$ to that on $H'$.

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Sources

- S. Shalev-Shwartz and S. Ben-David, [*Understanding Machine Learning: From Theory to Algorithms*](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf), Cambridge University Press, 2014, authors' copy, §1.6 (p. 27), §2.1 (p. 34 and footnote 1), Definition 3.4 and Remark 3.2 (p. 49): samples, outputs and proper learning. Remark 3.1 concerns measurability of the loss sections, not of the learner.
- For measurability of the maps, [Mathlib, `Measurable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Defs.lean#L492-L493) and [Mathlib, `MeasurableSpace.pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L598-L599).
