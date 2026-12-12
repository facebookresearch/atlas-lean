# Hausdorff dimension bounds for the expanding logistic survivor

Let $L_\mu(x)=\mu x(1-x)$ on $\mathbb R$ with $\mu>2+\sqrt5$, and put $K_\mu=\{x\in[0,1]:L_\mu^n(x)\in[0,1]\text{ for every }n\ge0\}$, where the superscript denotes iteration. For $s>1$ write $d(s)=\log 2/\log s$. Then

$$d(\mu)\le\dim_H K_\mu\le\begin{cases}1,&2+\sqrt5<\mu\le2+\sqrt8,\\ d\!\left(\sqrt{\mu(\mu-4)}\right),&\mu>2+\sqrt8.\end{cases}$$

The second regime gives a strictly positive dimension less than one. These are bounds, not an exact dimension formula for the nonlinear survivor.

## Depends on

- [Logistic Map](../../../smooth-dynamics/logistic-map-bifurcation/logistic-map.md)
- [Forward orbit](../../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md)
- [Hausdorff measure](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md): for this bounded set the Hausdorff dimension is $\inf\{s\ge0:\mathcal H^s(K_\mu)=0\}$.

## Proof depends on

- [The quadratic survivor beyond parameter four](../separated-quadratic-survivors.md): the two closed branches are $[0,c]$ and $[1-c,1]$, where $c=(1-\sqrt{1-4/\mu})/2$, and each maps onto $[0,1]$. Their survivor is exactly $K_\mu$. On them the smallest $|L_\mu^{\prime}|$ is $\mu(1-2c)=\sqrt{\mu(\mu-4)}$ and the largest is $\mu$.
- [Hausdorff dimension bounds from expansion on two separated interval branches](dimension-bounds-from-two-branch-expansion.md): the lower slope exceeds one for $\mu>2+\sqrt5$, so the two-branch estimate applies. Cap its upper bound by the ambient dimension one. The derivative-based upper bound becomes less than one exactly when the lower slope exceeds two, equivalently $\mu>2+\sqrt8$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=323), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §11.7, Theorem 11.22, p. 312, with the inverse branches and their slope bounds (11.51)–(11.54), p. 311. For the ambient bound see pinned Mathlib [dimension monotonicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L168 "dimH_mono") and [dimension of the real line](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L496 "Real.dimH_univ").
