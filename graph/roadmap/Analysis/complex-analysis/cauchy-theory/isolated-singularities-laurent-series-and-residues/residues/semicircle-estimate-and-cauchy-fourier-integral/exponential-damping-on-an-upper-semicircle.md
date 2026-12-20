# Exponential damping on an upper semicircle

Fix $R>0$ and traverse the upper semicircle from $R$ to $-R$ by $\gamma_R(\theta)=Re^{i\theta}$, $0\le\theta\le\pi$. Suppose $f$ is a continuous complex-valued function on that arc and $M\ge0$ satisfies $|f(z)|\le M$ there. For every real $s>0$,

$$
\left|\int_{\gamma_R} f(z)e^{isz}\,dz\right|\le\frac{\pi M}{s}.
$$

Here $\int_{\gamma_R}g(z)\,dz$ denotes the oriented integral $\int_0^\pi g(\gamma_R(\theta))\gamma_R'(\theta)\,d\theta$. No values of $f$ inside the semicircle are needed.

## Depends on

- [Circle in the plane](../../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md): the path stays on the upper half of the radius-$R$ circle about the origin.
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md): the amplitude is continuous in the relative topology of the arc.
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the oriented semicircle integral is defined through the real parameter.

## Proof depends on

- [Norm of an integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound the modulus of the parameter integral by the integral of its modulus.
- [Modulus of a complex power of a positive real](../../../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/perron-s-formula/norm-cpow-of-real.md): with positive base $e$, the exponential on the arc has modulus $e^{-sR\sin\theta}$.
- [Chord bound from Jordan's inequality](../../../../../../ComputerScience/quantum-algorithms/phase-estimation-coefficient-bound/norm-one-sub-exp-ge.md): at angle $2\theta$, the chord inequality is $\sin\theta\ge2\theta/\pi$ for $0\le\theta\le\pi/2$.
- [Integral of a decaying exponential kernel](../../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/integral-exp-neg-mul-sub.md): integrate the exponential majorant on $[0,\pi/2]$ and use $\sin(\pi-\theta)=\sin\theta$ on the other half.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [section 8, “Applications of Cauchy’s Residue Theorem”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S8_0708.pdf#page=2), Lemma 8.1 and its proof, printed p. 81.
