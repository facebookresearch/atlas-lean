# Sel'kov Glycolytic Oscillator Hopf Bifurcation

The Sel'kov glycolysis model has a unique positive equilibrium whose trace changes sign on an explicit curve, and when the equilibrium is unstable a trapping region forces a periodic orbit.

The Sel'kov model of phosphofructokinase kinetics, with $x$ the scaled ADP and $y$ the scaled fructose-6-phosphate concentration, is

$$
x' = -x + ay + x^2y, \qquad y' = b - ay - x^2y,
$$

with constants $a>0$ and $b>0$, for $x,y \ge 0$.

(i) Equilibrium. The unique equilibrium in $[0,\infty)^2$ is $(x^*,y^*) = (b,\ b/(a+b^2))$. Its Jacobian has determinant $a+b^2>0$ and trace

$$
\operatorname{tr} J = -\frac{b^4 + (2a-1)b^2 + a + a^2}{a+b^2} .
$$

(ii) Stability region. The trace vanishes if and only if $a \le 1/8$ and

$$
b^2 = \frac{1 - 2a \pm \sqrt{1-8a}}{2},
$$

both roots being positive for $0<a\le1/8$. For $0<a<1/8$ the equilibrium is a repeller when $b^2$ lies strictly between the two roots and asymptotically stable when $b^2$ lies outside the closed interval between them; for $a>1/8$ it is asymptotically stable for all $b>0$. On the curve the eigenvalues are $\pm i\sqrt{a+b^2}$, and wherever the trace crosses zero transversally and the first Lyapunov coefficient is nonzero a Hopf bifurcation occurs.

(iii) Periodic orbit. For all $a,b>0$ there is a compact positively invariant pentagon in $[0,\infty)^2$ containing the equilibrium in its interior, bounded by $x=0$, $y=0$, $y = b/a$, a segment of slope $-1$ and a vertical segment. Consequently, whenever the equilibrium is a repeller, the Poincaré–Bendixson theorem yields at least one nonconstant periodic orbit in the pentagon, surrounding the equilibrium.

## Context

Sel'kov's model was the first simple mechanism explaining sustained glycolytic oscillations, observed in yeast extracts, through substrate depletion and product activation of an allosteric enzyme. It is a standard example of a biochemical Hopf bifurcation.

## Depends on

None.

## Proof depends on

None.

## Expansion

Adding the equations gives $(x+y)' = b - x$, so equilibria have $x=b$ and then $y = b/(a+b^2)$, and differentiating gives the Jacobian, trace and determinant. The numerator of the trace is a quadratic in $b^2$ whose discriminant is $1-8a$, which gives the curve and the stability regions. For the trapping region, take the vertices $(0,0)$, $(0,b/a)$, $(b,b/a)$, $(X,b/a+b-X)$ and $(X,0)$, where $X \in (b, b+b/a)$ is a root of $b/a + b - X = X/(a+X^2)$, so the slanted edge meets the nullcline $x'=0$ at its lower end: on $x=0$, $x' = ay \ge 0$; on $y=0$, $y'=b>0$; on $y=b/a$ with $x \le b$, $y' = -x^2y \le 0$; on the slope $-1$ segment $(x+y)' = b-x \le 0$; and on the vertical segment $x' = -X + (a+X^2)y \le 0$ because $y \le X/(a+X^2)$ there. Prerequisites are the planar Poincaré–Bendixson theorem, positive invariance of a polygon from inward-pointing edge conditions, and the Hopf bifurcation theorem with transversality and a nonzero Lyapunov coefficient.

## Sources

- [E. E. Sel'kov, Self-oscillations in glycolysis. 1. A simple kinetic model, Eur. J. Biochem. 4 (1968) 79–86](https://doi.org/10.1111/j.1432-1033.1968.tb00175.x)
