# Conjugate reciprocity of the Dirichlet Green kernel

Let $I=[0,1]$, let $a\in C^2(I;\mathbb R)$ be strictly positive, $b\in C^1(I;\mathbb C)$, and $c\in C(I;\mathbb C)$. Consider the differential expressions

$$
Au=au''+bu'+cu,\qquad A^*v=(av)''-(\overline b v)'+\overline c v.
$$

Impose zero values at both endpoints on each unknown. Assume $Au=0$ has no nonzero $C^2(I;\mathbb C)$ solution with these boundary values. Let $g(x,y)$ and $g^*(x,y)$ be the continuous Green kernels for the direct and adjoint problems, respectively: for every pair of continuous complex forcings $f,h$, the functions $u(x)=\int_0^1g(x,y)f(y)\,dy$ and $v(x)=\int_0^1g^*(x,y)h(y)\,dy$ are $C^2$ on $I$, vanish at each endpoint and solve $Au=f$, $A^*v=h$, respectively. Then for all $x,y\in I$,

$$
g^*(x,y)=\overline{g(y,x)}.
$$

If $A^*w=Aw$ for every $C^2(I;\mathbb C)$ test with the endpoint conditions, its kernel is Hermitian: $g(x,y)=\overline{g(y,x)}$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Unique solvability of the adjoint Dirichlet problem](solving-the-adjoint-dirichlet-problem.md): both solution maps exist and are unique on continuous forcings.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): write $u=A^{-1}f$ and $v=(A^*)^{-1}h$ with the Dirichlet boundary conditions. Green’s identity gives $\int_I\overline{h}u=\int_I\overline{v}f$; the operators taking the forcing to the solution are thus adjoint in the integral pairing.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): continuous kernels on the compact square are integrable against continuous inputs. Exchanging the order of integration shows that the adjoint of the direct kernel operator has kernel equal to the complex conjugate of its transpose.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): smooth restrictions are dense in interval $L^2$, using Lebesgue measure restricted to the interval. Thus equality of the integral pairings on continuous forcings determines the bounded operators there.
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the continuous kernels define bounded operators on interval $L^2$. The pairing identity on continuous forcings extends by density and identifies the adjoint solution operator with the Hilbert adjoint of the direct solution operator.
- [Operators determined by square-integrable kernels](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): the bounded operators determine their square-integrable kernels up to null sets. Both kernels are continuous, and every nonempty relatively open part of the unit square has positive area, so their equality is pointwise.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=15), §10.3, (10.25) and the self-adjoint case immediately below, printed p. 258 (not read; unverified); Definition 10.11 and Proposition 10.12, pp. 254–255, for continuity and the solution formula (not read; unverified); §10.1, Proposition 10.7, pp. 248–249, for the inverse-adjoint identity used on p. 258 (not read; unverified).
