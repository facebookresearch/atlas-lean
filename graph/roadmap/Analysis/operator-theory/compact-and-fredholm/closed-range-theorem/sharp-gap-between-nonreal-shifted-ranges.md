# A sharp gap bound for the nonreal shifted ranges of a symmetric operator

Let $A$ be a densely defined closed symmetric operator on a separable complex Hilbert space. For $z\notin\mathbb R$ its shifted range $M_z=\operatorname{ran}(A-zI)$ is closed; denote the orthogonal projection onto it by $P_z$. If $z,w$ belong to the same open half-plane, then

$$
\|P_z-P_w\|\le \frac{|z-w|}{|w-\overline z|}<1.
$$

The same estimate holds for the projections onto the defect spaces $M_z^\perp=\ker(A^*-\overline z I)$. No self-adjoint extension is assumed. The bound is sharp for every pair in the upper half-plane, simultaneously, for the closure of $i\,d/dx$ on $C_c^\infty(0,\infty)$ in $L^2(0,\infty)$. Its negative realizes the lower-half-plane bound.

## Depends on

- [Symmetric operator](../../symmetric-and-closed-unbounded-operators/symmetric-operator.md): the hypothesis on $A$, and on the half-line example.
- [Closable operator and its closure](../../symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md): the half-line example is a closure.
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): defines $P_z$ from the closed subspace $M_z$; the defect-space projections are $I-P_z$ and $I-P_w$.
- [Kernel of the adjoint of a densely defined operator](../../symmetric-and-closed-unbounded-operators/kernel-of-the-adjoint.md): applied to $A-zI$, it gives $M_z^\perp=\ker(A^*-\overline zI)$.

## Proof depends on

- [Shifted norm identity for symmetric operators](../../spectral-theory/partial-hilbert-operators/cayley-isometries-and-defect-spaces/shifted-norm-identity-for-symmetric-operators.md) and
  [closedness of the shifted ranges at $\pm i$](../../spectral-theory/partial-hilbert-operators/cayley-isometries-and-defect-spaces/closedness-of-a-symmetric-operator-and-its-cayley-isometry.md), applied to $(A-\operatorname{Re}z\,I)/|\operatorname{Im}z|$.
- [The shifted range of the half-line differentiator as the kernel of a functional](shifted-range-of-the-half-line-differentiator.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Expansion

- A densely defined symmetric operator is closable, and its closure is symmetric.
- The norm of the difference of the orthogonal projections onto the lines of two unit vectors $u,v$ is $\sqrt{1-|\langle u,v\rangle|^2}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=86), AMS Graduate Studies in Mathematics 157 (2014), §2.2, Lemma 2.7 and (2.46), printed pp. 74–75, for the closed shifted range on which $P_z$ is defined; §2.6, (2.104), p. 91, for defects as orthogonal complements. The half-line differentiator, whose defect indices are posed as an exercise, is Problem 2.28, p. 94. The main result is derived here.
