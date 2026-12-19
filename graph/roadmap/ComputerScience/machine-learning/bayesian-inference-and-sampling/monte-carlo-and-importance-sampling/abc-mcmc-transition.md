# ABC-MCMC transition on parameters

Let $\Theta$ be a standard Borel space with a σ-finite measure $\lambda$.
Take a measurable prior density $p:\Theta\to[0,\infty)$ and a jointly
measurable proposal density $q:\Theta\times\Theta\to[0,\infty)$, with

$$
\int_\Theta p\,d\lambda=1,\qquad
\int_\Theta q(\theta,\vartheta)\,\lambda(d\vartheta)=1
\quad(\theta\in\Theta).
$$

As in rejection ABC, let $P_\theta$ be a probability kernel for simulated
data in a measurable space $\mathcal X$: each $P_\theta$ is a probability
measure on $\mathcal X$ and $\theta\mapsto P_\theta(B)$ is measurable for each
measurable $B\subseteq\mathcal X$. Fix an observed summary $s_{\rm obs}$, a
summary map $S$ and a discrepancy such that
$x\mapsto d(S(x),s_{\rm obs})$ is a measurable map from $\mathcal X$ to
$[0,\infty)$. For tolerance $\varepsilon\ge 0$ write

$$
A_\varepsilon=\{x:d(S(x),s_{\rm obs})\le\varepsilon\},\qquad
a_\varepsilon(\theta)=P_\theta(A_\varepsilon).
$$

At $\varepsilon=\infty$ take $A_\infty=\mathcal X$, so $a_\infty=1$:
there is no simulation test, only the Metropolis–Hastings step for the prior.

The **ABC-MCMC transition** $K_\varepsilon$ has state space
$D=\{\theta:p(\theta)>0\}$. From $\theta\in D$, draw $\vartheta$ with
density $q(\theta,\cdot)$, then draw fresh data $X'$ with conditional law
$P_\vartheta$. If $X'\in A_\varepsilon$, move to $\vartheta$ with the
Metropolis–Hastings acceptance probability for the prior,

$$
h(\theta,\vartheta)=
\begin{cases}
\min\left\{1,\dfrac{p(\vartheta)q(\vartheta,\theta)}
 {p(\theta)q(\theta,\vartheta)}\right\},&p(\theta)q(\theta,\vartheta)>0,\\
1,&p(\theta)q(\theta,\vartheta)=0.
\end{cases}
$$

If either test fails, keep $\theta$. Only the parameter is carried to the
next step. In kernel notation, set
$b(\theta,\vartheta)=q(\theta,\vartheta)a_\varepsilon(\vartheta)h(\theta,\vartheta)$.
For measurable $B\subseteq D$ the transition is

$$
K_\varepsilon(\theta,B)=\int_B b(\theta,\vartheta)\,\lambda(d\vartheta)
+\left(1-\int_\Theta b(\theta,\vartheta)\,\lambda(d\vartheta)\right)\delta_\theta(B),
$$

where $\delta_\theta$ is unit mass at $\theta$. This is a setwise formula, for each
$\theta\in D$ and each measurable $B\subseteq D$; it does not construct a kernel. That
$K_\varepsilon$ is a Markov kernel, measurable in $\theta$ with total mass one, is part of
the detailed balance theorem.

## Depends on

- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Background

- [Rejection ABC returns the tolerance-conditioned posterior](../rejection-sampling/abc-rejection-target-law-and-zero-tolerance-disc.md)

## Sources

- P. Marjoram, J. Molitor, V. Plagnol and S. Tavaré, [*Markov chain Monte Carlo without likelihoods*](https://pmc.ncbi.nlm.nih.gov/articles/PMC307566/), PNAS 100 (2003), 15324–15328, MCMC Without Likelihoods, F1–F5 with F3′ or F3″ (data or summary test and prior acceptance ratio).
- A. Lee and K. Łatuszyński, [*Variance bounding and geometric ergodicity of Markov chain Monte Carlo kernels for approximate Bayesian computation*](https://wrap.warwick.ac.uk/64724/2/WRAP_Lee_Biometrika-2014-Lee-655-71.pdf), Biometrika 101 (2014), §1, (2), and §2, Algorithm 2 and (5)–(6), pp. 656–659 (hit probability and parameter transition with $N=1$).
- G. O. Roberts and J. S. Rosenthal, [*General state space Markov chains and MCMC algorithms*](https://arxiv.org/pdf/math/0404033v4), Probability Surveys 1 (2004), §2.1, p. 23 of arXiv:math/0404033v4 (Metropolis–Hastings factor, including the zero-denominator convention).
- Mathlib, [standard Borel space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L83-L85), [kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Defs.lean#L50-L63) and [Markov kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Defs.lean#L136-L138).
