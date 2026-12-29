# The version-space algorithm with accurate estimates stops after few iterations

Use the setting and the notation of the page on the [optimistic version-space algorithm](optimistic-version-space-algorithm-for-model-ensembles.md) and put $D=dK$. Consider a run of the algorithm, possibly cut off after some iteration, in which all estimates are accurate:

- $|\hat v_t-v^{\pi_t}|\le\frac\varepsilon8$ in every iteration;
- $\bigl|\langle W,\hat Z_t-Z_{W_t}\rangle\bigr|\le\dfrac{\varepsilon}{30\sqrt D}$ for all $W\in\mathcal W_0$, and $|\hat y_t-y_{W_t}|\le\dfrac{\varepsilon}{60\sqrt D}$, in every iteration that reaches step 3.

Then:

1. $W^\ast$ is in every version space of the run.
2. If the run stops in step 2 and returns $\pi$, then $v^\pi\ge v^\ast-\varepsilon-(3\sqrt D+2)H\theta$.
3. Step 3 is carried out at most

$$
\frac{D\,\log(61\,DH/\varepsilon)}{\log(5/3)}
$$

times.

## Depends on

- [Optimistic version-space algorithm for linear combinations of base models](optimistic-version-space-algorithm-for-model-ensembles.md)

## Proof depends on

- [The value gap of an optimistic model as a linear function of the mixing weights](value-gap-of-an-optimistic-model-as-a-linear-function.md)
- [Volume of an ellipsoid cut to a thin slab away from one of its points](../../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/thin-slab-cut-of-an-ellipsoid.md)

## Expansion

First compare the bound in assertion 3 with the one in the cited lemma, which has another constant inside the logarithm. The proof encloses the constraints collected so far in ellipsoids of decreasing volume, all of which contain a fixed ball around $W^\ast$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, "Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles", AISTATS 2020, PMLR 108:2010–2020, in the numbering of arXiv:1910.10597v1, Appendix A, Lemmas A.6 and A.7 (not read; unverified), for a bound of the number of iterations by the volume of enclosing ellipsoids.
- The form given here and its proof are derived here.
