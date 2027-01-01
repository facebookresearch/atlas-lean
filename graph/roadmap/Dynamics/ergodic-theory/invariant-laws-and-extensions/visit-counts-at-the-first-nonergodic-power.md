# Visit counts at the first nonergodic power

**Almost-everywhere version of the argument in Paulin, correction to E.20(2), p. 79.** Let $T$ be an ergodic probability-preserving map of a probability space $(X,\mathcal{B},\mu)$, and suppose $n$ is the least positive integer for which $T^n$ is not ergodic. Let $A\in\mathcal{B}$ satisfy $0<\mu(A)<1$ and $1_A\circ T^n=1_A$ almost everywhere, where $1_A$ denotes the indicator of $A$. Then there is an integer $r$ with $1\le r<n$ such that for almost every $x\in X$,

$$
\sum_{i=0}^{n-1}1_A(T^i x)=r,
\qquad
\mu(A)=\frac{r}{n}.
$$

The visit count is invariant almost everywhere under $T$: shifting the sum by one replaces $1_A(x)$ with the equal term $1_A(T^n x)$. Ergodicity makes the integer-valued count almost surely constant. Its integral is $n\mu(A)$ by measure preservation, so the constant is $n\mu(A)$ and lies strictly between $0$ and $n$.

## Depends on

- [Ergodic iff invariants Trivial](../ergodic-structure/ergodic-iff-invariants-trivial.md)

## Proof depends on

- [Invariant functions are constant in an ergodic system](../ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=79), 2026–27, §2.6, correction to E.20(2), p. 79, the orbit-sum argument before the intersection step.
