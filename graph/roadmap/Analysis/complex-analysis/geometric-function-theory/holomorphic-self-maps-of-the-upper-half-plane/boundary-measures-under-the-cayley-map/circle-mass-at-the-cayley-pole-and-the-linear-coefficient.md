# Circle mass at the Cayley pole and the linear coefficient

Suppose $C(w)=ic+\int_{|\zeta|=1}(\zeta+w)/(\zeta-w)\,d\nu(\zeta)$ with $c$ real and $\nu$ a finite positive Borel measure. On $\operatorname{Im}z>0$ set $F(z)=iC((i-z)/(i+z))$. Excluding $\zeta=-1$, send the circle to the real line by $t(\zeta)=i(1-\zeta)/(1+\zeta)$. Let $\widetilde\mu$ be the image of $\nu$ restricted to that punctured circle, so $\widetilde\mu(E)=\nu(\{\zeta\ne-1:t(\zeta)\in E\})$ for each Borel $E\subset\mathbb R$. Then

$$F(z)=a+bz+\int_{\mathbb R}\left(\frac1{\lambda-z}-\frac{\lambda}{1+\lambda^2}\right)\,d\mu(\lambda),\qquad a=-c,\quad b=\nu(\{-1\}),\quad d\mu=(1+\lambda^2)\,d\widetilde\mu.$$

In particular $\int_{\mathbb R}(1+\lambda^2)^{-1}d\mu<\infty$. The atom giving $b$ does not enter the real-line pushforward.

## Depends on

- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [A Möbius map from the unit disk onto the upper half-plane](../../bij-on-cayley-ball-upper-half-plane.md): the linked disk-to-half-plane map is $w\mapsto i(1-w)/(1+w)$; its inverse on the half-plane is $z\mapsto(i-z)/(i+z)$. Only the boundary point $-1$ is omitted by the real-line parametrization.

## Proof depends on

- [Circle measure for functions of nonnegative real part](circle-measure-for-functions-of-nonnegative-real-part.md): put $w=(i-z)/(i+z)$. At $\zeta=-1$ the kernel multiplied by $i$ equals $z$. At every other boundary point it equals $(1+\lambda z)/(\lambda-z)$ with $\lambda=t(\zeta)$. The prefactor $i$ also changes $ic$ to $-c$.
- [Change of variables formula for expected values](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): apply the image-measure integration rule of Theorem A.31 to the restriction of $\nu$ to the punctured circle. The linked probability version suffices after normalizing its mass and applying it to real and imaginary parts; zero restricted mass gives a zero integral. With $d\mu=(1+\lambda^2)d\widetilde\mu$, keep the compensated integrand together: multiplying it by $1+\lambda^2$ gives $(1+\lambda z)/(\lambda-z)$, bounded for each fixed $\operatorname{Im}z>0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=134), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, (3.89)–(3.90), p. 120, Theorem 3.20, (3.94)–(3.95), p. 121, and the proof of Theorem 3.20 on p. 122, which explicitly identifies the image measure, constant and slope; change of variables in Theorem A.31, (A.57), p. 323.
- Pinned Mathlib supplies [integration against an image measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L1087-L1092) and [integration against a density](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L251-L255). These are integration rules, not the Cayley transfer result.
