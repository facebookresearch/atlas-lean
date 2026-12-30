# The stimulus law given a spike in a linear–nonlinear model

On a probability space let $S$ be a stimulus in $\mathbb R^d$ with $d\ge 1$
and $E\|S\|<\infty$, and let $Y\in\{0,1\}$ indicate a spike. In the single-filter
linear–nonlinear (LN) model, a nonzero filter $w\in\mathbb R^d$ and a Borel
function $N:\mathbb R\to[0,1]$ specify the spike probability by

$$
T=w\cdot S,\qquad E[Y\mid\sigma(S)]=N(T)\quad\text{almost surely}.
$$

Suppose $p=E[N(T)]>0$. Then $P(Y=1)=p$, and for every Borel function
$h:\mathbb R^d\to\mathbb R$ with $E|h(S)|<\infty$,

$$
E[h(S)\mid Y=1]=\frac{E[h(S)N(T)]}{p}.
$$

In particular, the stimulus law given a spike assigns each Borel set $B$
probability $E[1_{\{S\in B\}}N(T)]/p$. The weighted first moment satisfies
$E[\|S\|N(T)]<\infty$, and the **population spike-triggered average** is

$$
M=E[S\mid Y=1]=\frac{E[S N(T)]}{p}.
$$

No symmetry of the stimulus law is required.

## Depends on

- [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Taking out what is known](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Integrals of a conditional expectation](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

## Sources

- The conditional law and mean are derived here.
- For the LN model and spike-triggered average conventions only: E. J. Chichilnisky, [*A simple white noise analysis of neuronal light responses*](https://doi.org/10.1080/713663221), Network: Comput. Neural Syst. 12 (2001), 199–213, equation (1) and the derivation that follows (not read; unverified).
