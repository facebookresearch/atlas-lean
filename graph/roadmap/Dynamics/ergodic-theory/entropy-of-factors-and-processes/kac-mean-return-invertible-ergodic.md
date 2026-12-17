# Mean return time in an invertible ergodic system

Let $T$ be a measure-preserving automorphism of a probability space $(X,\mathcal B,\mu)$. Assume $T$ is ergodic, meaning every measurable set invariant modulo null sets has measure zero or one. Let $A\in\mathcal B$ have $\mu(A)>0$. On $A$, let $r_A(x)$ be the least integer $n\ge 1$ such that $T^n x\in A$, with value $+\infty$ if there is no such integer. For the probability $\mu_A(B)=\mu(B\cap A)/\mu(A)$ on $A$,

$$\int_A r_A\,d\mu_A=\frac{1}{\mu(A)}.$$

## Depends on

- [Measure-preserving automorphism](../genericity-of-weak-mixing/automorphism.md)
- [What a return time measures](../return-maps-and-excursions/return-clock-and-section-law.md)

## Proof depends on

- [Positive-measure sets sweep an ergodic system](ergodic-sections-sweep.md)

## Sources

- M. Hochman, Notes on ergodic theory, Hebrew University of Jerusalem lecture notes, 5 July 2017, §3.3, Theorem 3.3.1 and proof, p. 18, https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf
