# Two expanding branches after a snap-back return

Suppose the $C^1$ interval map $f$ has a hyperbolic repellor $p$ with a nondegenerate snap-back return. In every sufficiently small neighborhood $U$ of $p$ there are disjoint compact intervals $I_0,I_1\subseteq U$ and a positive integer $n$ such that

$$
 I_0\cup I_1\subseteq f^n(I_i)\quad(i=0,1),\qquad
 \inf_{x\in I_0\cup I_1}|(f^n)'(x)|>1.
$$

Both branches are for the same iterate $f^n$.

## Depends on

- [Snap-back orbit and nondegenerate return](snap-back-orbit-and-nondegenerate-return.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Contracting local inverse at an interval repellor](contracting-local-inverse-at-a-repellor.md)
- [Iterates of a contracting map converge to its fixed point](../../../../Analysis/fixed-point-theory/banach-contraction-principle/tendsto-iterate-fixed-point.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): multiply the real derivatives along the return and the expanding part of each branch.

## Expansion

Attach the localization of the nontrivial return by a backward iterate under $g$, and the interval refinements and derivative bounds for a single common iterate in the proof of Theorem 11.24 (§11.7, p. 314).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=325), AMS Graduate Studies in Mathematics 140, author's preliminary version, §11.7, p. 314, construction and derivative bounds on the two intervals in the proof of Theorem 11.24.
