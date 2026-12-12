# A sharp gap bound for the nonreal shifted ranges of a symmetric operator

Let $A$ be a densely defined closed symmetric operator on a separable complex Hilbert space. For $z\notin\mathbb R$ its shifted range $M_z=\operatorname{ran}(A-zI)$ is closed; denote the orthogonal projection onto it by $P_z$. If $z,w$ belong to the same open half-plane, then

$$
\|P_z-P_w\|\le \frac{|z-w|}{|w-\overline z|}<1.
$$

The same estimate holds for the projections onto the defect spaces $M_z^\perp=\ker(A^*-\overline z I)$. No self-adjoint extension is assumed. The bound is sharp for every pair in the upper half-plane, simultaneously, for the closure of $i\,d/dx$ on $C_c^\infty(0,\infty)$ in $L^2(0,\infty)$. Its negative realizes the lower-half-plane bound.

## Depends on

- [Symmetric operator](../../symmetric-and-closed-unbounded-operators/symmetric-operator.md): symmetry makes $\langle u,Au\rangle$ real on $D(A)$, so $\|(A-z)u\|^2=\|(A-\operatorname{Re}z)u\|^2+|\operatorname{Im}z|^2\|u\|^2=\|(A-\overline z)u\|^2$. If $(A-z)u_j$ converges, $u_j$ is Cauchy by this lower bound; then $Au_j$ converges as well, and closedness puts the limit in the range.
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): orthogonality to $(A-z)D(A)$ means exactly membership in the kernel of $(A-z)^*=A^*-\overline z I$. The defect-space projections are $I-P_z$ and $I-P_w$.

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): put $k=(w-\overline z)/(z-\overline z)\ne0$ and $d=|z-w|/|w-\overline z|$. For $y=(A-z)u$ the vector $(A-w)u/k$ lies in $M_w$. Their difference has norm $d\|y\|$, since $(A-w)-k(A-z)=(1-k)(A-\overline z)$ on the common domain. Hence $\|(I-P_w)P_z\|\le d$. Interchanging the parameters gives $\|(I-P_z)P_w\|\le d$, and the same estimate for its adjoint. Now $(P_z-P_w)x=(I-P_w)P_zx-P_w(I-P_z)x$ is a difference of orthogonal vectors of norms at most $d\|P_zx\|$ and $d\|(I-P_z)x\|$, respectively. Squaring proves the bound. It is strictly below one because $|w-\overline z|^2-|w-z|^2=4\operatorname{Im}z\operatorname{Im}w>0$.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): for the half-line example the smooth compactly supported domain is dense (cut off away from zero and infinity, then smooth); integration by parts gives symmetry and hence closability. For $\operatorname{Im}z>0$, let $L_z(h)=\int_0^\infty e^{izx}h(x)\,dx$, bounded on $L^2$ by Cauchy–Schwarz. On test functions the image of $i\,d/dx-z$ consists of exactly the tests with $L_z(h)=0$: integrate $(e^{izx}u)^\prime=-i e^{izx}h$ from zero. The primitive times $e^{-izx}$ vanishes again beyond the support precisely when this moment vanishes. The test functions with zero moment are dense in $\ker L_z$: from any approximating tests subtract their moments times a fixed test with moment one (multiply a unit-integral bump by $e^{-izx}$). The graph closure therefore has $M_z=\ker L_z$, using closedness of the shifted range above.
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): the orthogonal complement is spanned by the unit vector $v_z(x)=\sqrt{2\operatorname{Im}z}\,e^{-i\overline z x}$. Integration gives $|\langle v_z,v_w\rangle|=2\sqrt{\operatorname{Im}z\operatorname{Im}w}/|w-\overline z|$. On $v_z$ the difference of the two line projections has norm $\sqrt{1-|\langle v_z,v_w\rangle|^2}=d$, giving the matching lower bound. Replacing the generator by its negative changes $M_z$ to $M_{-z}$, moving this example to the lower half-plane.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=86), AMS Graduate Studies in Mathematics 157 (2014), §2.2, Lemma 2.7 and (2.46), printed pp. 74–75, for the shifted range and symmetric norm identity; §2.6, (2.104), p. 91, for defects as orthogonal complements. Computing the defect indices of the half-line differentiator is posed as an exercise in Problem 2.28, p. 94. The quantitative two-parameter projection bound and its simultaneous sharpness are deductions here.
