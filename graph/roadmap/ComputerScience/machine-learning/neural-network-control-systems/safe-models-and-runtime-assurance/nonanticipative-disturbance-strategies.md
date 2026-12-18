# Nonanticipative disturbance strategies in a differential game

Fix $T>0$ and a starting time $t\in[-T,0]$. The control and disturbance take values in compact sets $U\subseteq\mathbb R^m$ and $D\subseteq\mathbb R^p$, respectively. We take the input sets to be nonempty, allowing singletons. Write $\mathcal U_t$ and $\mathcal D_t$ for the measurable signals on $[t,0]$ with values in the respective sets, identifying signals equal almost everywhere. We use Lebesgue measure in time and the Borel sets in the input spaces.

A disturbance strategy is a map $\gamma:\mathcal U_t\to\mathcal D_t$. It belongs to the **nonanticipative** class $\Gamma_t$ if for every $s\in[t,0]$ and every $u,\hat u\in\mathcal U_t$,

$$
u=\hat u\ \text{a.e. on }[t,s]
\quad\Longrightarrow\quad
\gamma[u]=\gamma[\hat u]\ \text{a.e. on }[t,s].
$$

The game uses a bounded, uniformly continuous field $f:\mathbb R^n\times U\times D\to\mathbb R^n$ that is Lipschitz in the state. We use the common Lipschitz constant in the state from Mitchell, Bayen and Tomlin's estimate (14). For $x\in\mathbb R^n$ and signals $u,d$, write $X^{u,d}_{x,t}$ for the absolutely continuous trajectory with

$$
X(t)=x,\qquad \dot X(s)=f(X(s),u(s),d(s))\quad\text{for a.e. }s\in[t,0].
$$

Against $u$ the disturbance signal is $d=\gamma[u]$. The convention on trajectories includes the one-point interval when $t=0$.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

## Sources

- I. M. Mitchell, A. M. Bayen and C. J. Tomlin, [*A time-dependent Hamilton–Jacobi formulation of reachable sets for continuous dynamic games*](https://www.cs.ubc.ca/~mitchell/Papers/publishedIEEEtac05.pdf), IEEE Transactions on Automatic Control 50 (2005), §II-A, p. 948, (1), Assumptions 1–2 and the definition of $\Gamma(t)$; Appendix A, p. 954, (13)–(14) for the integral formulation and state estimate.
