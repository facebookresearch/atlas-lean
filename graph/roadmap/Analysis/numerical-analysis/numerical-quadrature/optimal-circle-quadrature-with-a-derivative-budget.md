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
- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): *locally* absolutely continuous means absolutely continuous on every compact interval, equivalently, by periodicity, on one period $[0,L]$.

## Proof depends on

- [Composite trapezoidal rule](trapezoidal-integral.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- The main result is derived here.
