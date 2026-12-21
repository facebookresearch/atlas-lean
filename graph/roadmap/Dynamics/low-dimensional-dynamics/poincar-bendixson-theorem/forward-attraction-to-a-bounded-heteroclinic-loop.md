# Forward attraction to a bounded heteroclinic loop

In the Euclidean plane consider the autonomous system

$$
\dot x=y+x^2+\tfrac14 x(1-y-2x^2),\qquad \dot y=-2x(1+y).
$$

Let $D=\{(x,y):-1<y<1-2x^2\}$. Its boundary $B$ is the union of the arcs of $y=-1$ and $y=1-2x^2$ with $-1\le x\le 1$. Each open arc is an orbit connecting the two equilibria $(-1,-1)$ and $(1,-1)$, where an equilibrium is a zero of the vector field.

Every solution starting in $D\setminus\{(0,0)\}$ approaches $B$ in forward time: it eventually stays in every open neighborhood of $B$. There exists an orbit starting in $D$ that tends to $(0,0)$ as $t\to-\infty$ and has the entire loop $B$ as its forward limit set. That is, for this orbit the limits of convergent sequences of positions at times tending to $+\infty$ are exactly the points of $B$.

## Depends on

- [The Euclidean plane](plane.md)
- [Forward orbit under an autonomous vector field](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/forward-orbit.md)

## Proof depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): confinement to the closed, bounded lens rules out a finite endpoint of the solution.
- [A function nonincreasing along an orbit is constant on its ω-limit set](../../smooth-dynamics/lasalle-s-invariance-principle/exists-forall-eq-of-mem-omega-limit.md): on the compact invariant lens use $-H$, since $H=x^2(1+y)+y^2/2$ is nondecreasing in forward time. This constrains the limit set to a single level; by itself it does not show that both connecting orbits belong to that set.

## Related topics

- [Poincaré–Bendixson theorem](poincare-bendixson.md): the limit set here contains equilibria but is not a single equilibrium or a periodic orbit.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author's preliminary version of AMS Graduate Studies in Mathematics 140 (2012), [§7.3, first example after Theorem 7.16 and Figure 7.9, printed p. 224](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=235) (vector field with $\alpha=1/4$, invariant curves, equilibria, and the orbit depicted); [conclusion of the same example, p. 225](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=236) (monotonicity of $H$ and approach to the boundary for all nonstationary interior solutions).
- For the invariance used in the independent whole-loop verification, pinned Mathlib gives [invariance of an omega-limit set under the flow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/OmegaLimit.lean#L303-L312). Use the complete flow on the invariant closed lens; this is an input, not the worked example.
