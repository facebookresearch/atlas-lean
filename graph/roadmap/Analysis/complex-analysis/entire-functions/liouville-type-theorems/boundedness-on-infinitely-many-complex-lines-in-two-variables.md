# Boundedness on infinitely many complex lines in two variables

Let $f:\mathbb C^2\to\mathbb C$ be entire. If its restriction to each of infinitely many distinct complex lines through the origin is bounded, then $f$ is constant. The bound may depend on the line.

Neither finitely many lines nor an increase in dimension gives the same rigidity: in $\mathbb C^n$, $n\ge2$, every prescribed finite collection of lines through the origin admits a nonconstant entire function bounded on all of them. In $\mathbb C^3$ some nonconstant entire function is bounded on infinitely many distinct complex lines through the origin.

## Depends on

- [Linear map](../../../../Algebra/modules/linear-map.md): a complex line through zero is the image of a nonzero complex-linear map $t\mapsto tv$ from $\mathbb C$, not a real line in the complex plane.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): entire means complex differentiable on the whole vector space. Boundedness on a line is a bound on the modulus over all complex values of its parameter.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): restriction to a complex affine line gives an entire function of one variable: its derivative is the composition of the complex-linear derivatives.
- [An entire function of sublinear growth is constant](exists-const-of-differentiable-of-tendst.md): on each tested line, the bounded entire restriction $h$ satisfies $h(t)/t\to0$ as $|t|\to\infty$. Hence $h$ is constant and its value is $f(0)$. The conclusion on one line uses no bounds from the other lines.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/finite-zeros-in-ball-of-not-identically.md): every direction in $\mathbb C^2$ has a representative $(1,s)$ or $(s,1)$ with $|s|\le1$. After swapping coordinates if necessary, infinitely many tested directions are of the first kind, with distinct slopes. For each fixed $t$, the entire function $s\mapsto f(t,ts)-f(0)$ vanishes at all these slopes. On every disc $|s|<R$ with $R>1$, its infinitely many zeros force it to vanish identically. As $R$ is arbitrary, $f(t,ts)=f(0)$ for all $t,s$. This covers the set where the first coordinate is nonzero, and continuity gives the remaining points.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): for each of finitely many prescribed lines in $\mathbb C^n$, choose a nonzero linear form annihilating its direction. For example, if $v_i\ne0$ and $j\ne i$, use $v_i z_j-v_j z_i$. The product of these forms vanishes on every listed line but not everywhere: along $(1,t,\ldots,t^{n-1})$ each form is a nonzero polynomial with only finitely many roots. Thus for a nonempty list the product is nonconstant; for an empty list take a coordinate function. In $\mathbb C^3$ the coordinate $z_3$ vanishes on all lines in the plane $z_3=0$, including the distinct directions $(1,s,0)$ for $s\in\mathbb C$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=26), v4.5 (December 9, 2026), §1.2. The finite-line examples, the rigidity in two variables, and the counterexample in three are posed as an exercise in Exercise 1.2.14(a)–(c), printed p. 26. The preceding Exercise 1.2.13 uses one-variable Liouville on restrictions; the bounded-slope argument and the two examples above verify Exercise 1.2.14.
