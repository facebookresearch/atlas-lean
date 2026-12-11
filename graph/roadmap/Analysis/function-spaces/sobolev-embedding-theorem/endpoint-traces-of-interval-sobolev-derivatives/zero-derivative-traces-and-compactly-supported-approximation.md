# Zero derivative traces and compactly supported approximation

Let $I=(a,b)$ be a nonempty real interval, with either end allowed to be infinite, and let $m\ge1$ be an integer. Use complex $H^m(I)$: $f,f',\dots,f^{(m)}$ are in $L^2(I)$ and the derivatives of orders $0$ through $m-1$ have locally absolutely continuous representatives whose almost-everywhere derivatives are the next derivatives. The closure of $C_c^\infty(I)$ in the norm $\|f\|_{H^m}^2=\sum_{j=0}^m\|f^{(j)}\|_2^2$ consists exactly of the functions for which all endpoint limits of $f^{(j)}$, $0\le j<m$, are zero. In particular $H_0^m(\mathbb R)=H^m(\mathbb R)$: neither infinite endpoint imposes a further condition.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md): the abstract zero-boundary space is the closure in the Sobolev norm; the interval result identifies it by all the indicated one-sided limits.

## Proof depends on

- [Finite and infinite endpoint limits of Sobolev derivatives](finite-and-infinite-endpoint-limits-of-sobolev-derivatives.md): an infinite endpoint contributes no restriction, because each of the required limits already vanishes there.
- [Local smooth approximation of Sobolev functions by mollification](../../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): once approximation by functions supported compactly in the interval has been obtained, mollification away from the boundary gives smooth approximants. The cited local convergence alone cannot justify cutting off an arbitrary function at a finite boundary.

## Expansion

Attach the interval approximation with all derivatives of orders below m vanishing at each finite endpoint, including the control of the boundary cutoff in the full Sobolev norm. This is the density step assigned in Problem 2.33, pp. 96–97; local interior mollification alone does not prove it.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=108), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.7, (2.122) and the assertion following it, p. 96. The equivalence with the closure is stated here; its proof is posed in Problem 2.33, pp. 96–97.
