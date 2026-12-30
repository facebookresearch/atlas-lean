# Optimal quadrature on a circle with a squared-derivative budget

Let $L>0$. Consider real, $L$-periodic, locally absolutely continuous functions $f$ satisfying $\int_0^L|f'(x)|^2\,dx\le1$. The target is the integral $I(f)=\int_0^L f(x)\,dx$, not the mean. Given $m\ge1$ distinct sample points, take lifts $x_1<\cdots<x_m<x_{m+1}=x_1+L$ and write $h_j=x_{j+1}-x_j$. Among all functions of the sampled values, the smallest worst-case absolute error is

$$
 E=\left(\frac1{12}\sum_{j=1}^m h_j^3\right)^{1/2}.
$$

The nonuniform trapezoid rule $Q(f)=\sum_{j=1}^m h_j(f(x_j)+f(x_{j+1}))/2$ attains this error. For any budget $N\ge1$, even if the nodes are selected adaptively and the returned estimate is nonlinear, the smallest worst-case error of a deterministic algorithm using at most $N$ point values is

$$
 \frac{L^{3/2}}{\sqrt{12}\,N}.
$$

It is attained by the trapezoid rule on $N$ equally spaced points. Among fixed configurations of at most $N$ distinct nodes, only $N$ equal gaps attain this least error (up to rotation and relabeling).

## Depends on

- [Quadrature rule](quadrature-rule.md): here the weight is one.
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): *locally* absolutely continuous means absolutely continuous on every compact interval, equivalently, by periodicity, on one period $[0,L]$.

## Proof depends on

- [Composite trapezoidal rule](trapezoidal-integral.md): the equal-gap rule that attains the optimum.
- [Absolute continuity of a Lipschitz map on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-of-a-lipschitz-map-on-an-interval.md): the Lipschitz kernel $v$ belongs to the class.
- [The error of the nonuniform periodic trapezoid rule is $\int v'f'$ for the piecewise quadratic kernel $v(x_j+z)=z(h_j-z)/2$](error-identity-of-the-nonuniform-periodic-trapezoid-rule.md): the error identity and $\int v'^2=\int v=\frac1{12}\sum_jh_j^3$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for the form $\int uw$ on square-integrable functions on a period, giving the upper bound.
- [A deterministic adaptive algorithm cannot beat $\sup|S(f)|$ over the functions of a symmetric class that vanish at the nodes it takes on zero data](lower-bound-for-adaptive-algorithms-from-opposite-functions.md): with $\pm v/\|v'\|_2$, for the lower bound for fixed and adaptive nodes.
- [Strict Jensen inequality for averages](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/strict-jensen-for-integrals.md): with $t\mapsto t^3$ on $[0,\infty)$ and the uniform probability on the gaps, for $\sum_jh_j^3\ge L^3/m^2$ and the equal-gap characterization.

## Expansion

- Formalize the optimal error of circle quadrature with a squared-derivative budget.

## Sources

The assertions for the periodic squared-derivative budget are the fixed-mesh error and its trapezoid rule, the optimum over deterministic algorithms using at most $N$ samples, and the equal-gap characterization among fixed meshes.

The main result is derived here.
