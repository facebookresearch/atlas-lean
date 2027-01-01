# Heat evolution for a nonpositive self-adjoint operator

Let $A$ be a self-adjoint operator with domain $D(A)$ in a complex Hilbert space $H$. Assume $\langle Av,v\rangle\le 0$ for every $v\in D(A)$. For each $v\in D(A)$ the initial value problem

$$
u(0)=v,\qquad u'(t)=Au(t)\quad(t\ge 0)
$$

has exactly one solution $u\in C^1([0,\infty);H)$ taking values in $D(A)$, with the derivative at zero taken from the right. Write $T(t)v=u(t)$. These solution maps are linear contractions on $D(A)$ and extend uniquely by continuity to $H$. The extensions are the spectral exponentials $T(t)=e^{tA}$. They form a strongly continuous contraction semigroup: $T(0)=I$, $T(s+t)=T(s)T(t)$ for $s,t\ge0$, and for every $v\in H$,

$$
\|T(t)v\|\le\|v\|\quad(t\ge0),\qquad t\longmapsto T(t)v\ \text{is norm-continuous on }[0,\infty).
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../../operator-theory/strongly-continuous-contraction-semigroups.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): order one within the time interval $[0,\infty)$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Strict derivative of the squared norm](../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Norm bound for multiplication operators on L²](../../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-le.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)

## Expansion

- Prove that a self-adjoint operator $A$ with $\langle Av,v\rangle\le0$ for every $v\in D(A)$ is unitarily equivalent to multiplication by a measurable function $f:X\to(-\infty,0]$ on $L^2(X,\mu)$ for some measure space $(X,\mu)$ (used without proof in Driver, 2003, Chapter 44, proof of Theorem 44.13, p. 939).
- Prove that if $u\in C^1([0,\infty);H)$ takes values in $D(A)$ and $u'=Au$, then $\frac{d}{dt}\|u(t)\|^2=2\operatorname{Re}\langle Au(t),u(t)\rangle\le0$ (Driver, 2003, Chapter 44, proof of Theorem 44.13, p. 939).
- Prove that for a measurable $f:X\to(-\infty,0]$ and $u_0$ in the domain of multiplication by $f$, the map $t\mapsto e^{tf}u_0$ from $[0,\infty)$ to $L^2(X,\mu)$ is differentiable at every $t>0$ with derivative $fe^{tf}u_0$ (Driver, 2003, Chapter 44, proof of Theorem 44.13, p. 939).
- Prove that for a measurable $f:X\to(-\infty,0]$ and $u_0$ in the domain of multiplication by $f$, the map $t\mapsto e^{tf}u_0$ has right derivative $fu_0$ at $t=0$ in $L^2(X,\mu)$ (stated without proof in Driver, 2003, Chapter 44, proof of Theorem 44.13, p. 939).
- Prove that for a measurable $f:X\to(-\infty,0]$ and every $g\in L^2(X,\mu)$, the map $t\mapsto e^{tf}g$ is continuous from $[0,\infty)$ to $L^2(X,\mu)$ (Driver, 2003, Chapter 44, proof of Theorem 44.13, p. 939).
- Prove that for a measurable $f:X\to(-\infty,0]$ and $s,t\ge0$, multiplication by $e^{(s+t)f}$ is the composition of multiplication by $e^{sf}$ and by $e^{tf}$ (stated without proof in Driver, 2003, Chapter 44, Theorem 44.13, p. 938, with the extension identified as multiplication by $e^{tf}$ in its proof, p. 939).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 44, Theorem 44.13, equations (44.8)–(44.9) and item 1, printed pp. 938–939; identification by spectral multiplication in the proof on p. 939.
