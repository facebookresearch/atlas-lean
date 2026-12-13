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

- [Quadrature rule](quadrature-rule.md): here the weight is one. A linear combination of sample values is allowed, but the lower bounds apply without a linearity assumption. Constants have no budget cost.

## Proof depends on

- [Composite trapezoidal rule](trapezoidal-integral.md): let $l$ be the continuous periodic piecewise affine interpolant of the samples. Its integral is $Q(f)$: each affine piece integrates to the length of its gap times the average of its ends. For equally spaced nodes the endpoint weights combine to $L/N$ at each circular node. Define a periodic function $v$ on the $j$th gap by $v(x_j+z)=z(h_j-z)/2$, $0\le z\le h_j$. These quadratics solve $-v^{\prime\prime}=1$ with both values zero. Their continuous join is absolutely continuous even though the slopes may jump. Direct integration gives $I(v)=\sum_jh_j^3/12$ and $\int_0^L |v^\prime|^2=\sum_j\int_0^{h_j}(h_j/2-z)^2\,dz=E^2$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): put $d=f-l$. Its endpoints on every gap are zero. Integrating by parts there gives $\int d=\int v^\prime d^\prime$. Also $\int v^\prime l^\prime=0$ on each gap, since $l^\prime$ is constant and $v$ has zero endpoint difference. Summing yields $I(f)-Q(f)=\int_0^L v^\prime f^\prime$, whose absolute value is at most $E$ by Cauchy–Schwarz. Both $v/E$ and $-v/E$ are admissible, vanish at all the nodes, and have integrals $E$ and $-E$. Every estimate for these common data is wrong by at least $E$ on one of the two functions. This proves sharpness even at a single node and for nonlinear recovery.

For an adaptive deterministic algorithm, follow its execution on the identically zero function, including its stopping decision. If it takes no samples, its error on unrestricted constants is unbounded. Otherwise remove repetitions and sort the resulting $m\le N$ distinct nodes. Construct the two functions just given using exactly these gaps. Induction on the queries shows that every value returned by either function is zero at the next node chosen on this execution, so both the stopping point and the estimate coincide. Its worst-case error is at least $E$. By strict convexity of $h^3$ for $h>0$, $\sum_j h_j^3\ge L^3/m^2\ge L^3/N^2$, with equality exactly for $m=N$ and all gaps equal. The equally spaced rule achieves the resulting bound by the upper estimate already proved.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=221), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.2, (6.1.15)–(6.1.16), printed p. 211, for the stationary inhomogeneous Dirichlet problem on an interval, specialized here to a unit source, unit diffusivity and zero end values. The circular quadrature rule, its exact error on each mesh, and optimality against adaptive sampling are deductions here.
