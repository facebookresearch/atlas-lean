# A parallelogram and diffusivity from retained heat

Let $P$ be a nondegenerate parallelogram in the Euclidean plane. Heat evolves on the **entire plane**, with initial temperature $\mathbf1_P$ and unknown constant diffusivity $\kappa>0$. At each observation time the only reading is the unnormalized heat $H(t)=\int_P u(x,t)\,dx$ retained in the original set. No condition is imposed on its edges: heat may leave and return. Values at any positive sequence tending to zero determine $\kappa$ and the parallelogram up to Euclidean isometry, including reflection.

Write $a\ge b>0$ for the side lengths, $0<\theta\le\pi/2$ for the smaller interior angle and $A=ab\sin\theta$ for the area. There are four small-time invariants. In the expansion $H(t)=A-B\sqrt t+Ct+R(t)$ the coefficients and the exponential rate of the remainder are

$$ B=\frac{2\sqrt\kappa}{\sqrt\pi}(a+b),\qquad C=\frac{4\kappa}{\pi}\big(1+(\pi/2-\theta)\cot\theta\big),\qquad D=-\lim_{t\downarrow0}t\log R(t)=\frac{(b\sin\theta)^2}{4\kappa}.$$

In particular $R(t)>0$ for sufficiently small $t$. The rate is the same formula when the two altitudes tie. It measures a physical length divided by the square root of diffusivity, so no separate measurement of the time scale is needed. The inverse from the **four extracted invariants** to $(a,b,\theta,\kappa)$ is uniformly $1/2$-Hölder on compact nondegenerate parameter sets and is Lipschitz away from right angles. The Hölder exponent cannot be increased uniformly through rectangles. No stability is asserted for extracting an exponentially small signal from noisy heat readings.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): at time $t$ a whole-plane heat displacement $Z$ has density $(4\pi\kappa t)^{-1}\exp(-|z|^2/(4\kappa t))$; hence it is a centered Gaussian with covariance $2\kappa t I$. The observation retains ordinary Euclidean area, not area normalized to one.

## Proof depends on

- [Short-time heat convolution for data of Gaussian growth](short-time-heat-convolution-for-gaussian-growth-data.md): the bounded indicator is admissible Gaussian convolution data, with the time in the covariance-one convention replaced by $2\kappa t$. Integrating the free convolution over $P$ and using Fubini gives $H(t)=\mathbb E|P\cap(P+Z)|$. Write $h_1=b\sin\theta$ for the distance between the sides of length $a$, and $h_2=a\sin\theta$ for the other altitude. Choose unit normals $n_1,n_2$ to the two pairs of sides making angle $\theta$ (their signs will not matter). The linear coordinate map with rows $n_i^T/h_i$ takes $P$ to an axis-parallel unit square up to translation. A translated unit interval overlaps itself in length $(1-|v|)_+$, where $x_+=\max(x,0)$. Returning to physical area gives the exact formula

$$H(t)=A\,\mathbb E[(1-X)_+(1-Y)_+],\qquad X=|n_1\cdot Z|/h_1,\quad Y=|n_2\cdot Z|/h_2.$$

To compute the three algebraic coefficients, first remove both positive-part operations. Each absolute normal projection has mean $2\sqrt{\kappa t/\pi}$. For the product write the isotropic Gaussian in polar coordinates: the direction is uniform, independent of the radius, and the mean squared radius is $4\kappa t$. The angular mean of $|\cos\phi\cos(\phi-\theta)|$ is $[\sin\theta+(\pi/2-\theta)\cos\theta]/\pi$. Indeed integrate over $[-\pi/2,\pi/2]$ and divide by $\pi$; the product is negative just on $[-\pi/2,\theta-\pi/2]$, where its integral is $(\theta\cos\theta-\sin\theta)/2$, and its integral without absolute value on the whole interval is $\pi\cos\theta/2$. Expanding $A\mathbb E[(1-X)(1-Y)]$ now gives $A-B\sqrt{t}+Ct$, since $A/h_1=a$, $A/h_2=b$ and $A/(h_1 h_2)=1/\sin\theta$.

**The first exponential correction.** As a function of displacement $z$, the correction integrand divided by $A$ is zero if $X,Y\le1$, positive if exactly one exceeds one and the other is strictly below one, and negative if both exceed one. Its absolute value is bounded by a fixed multiple of $1+|z|^2$. Every nonzero contribution has $|z|\ge h_1$. The closed double-escape set $\{|n_1\cdot z|\ge h_1,\ |n_2\cdot z|\ge h_2\}$ has distance $h_*>h_1$ from zero: the only points of norm $h_1$ satisfying the first constraint are $\pm h_1 n_1$, and their other projection has modulus $h_1\cos\theta<h_2$. The minimum exists by closedness and coercivity of the norm. This strict gap holds even for $h_1=h_2$.

By radial integration of the Gaussian, the integral of $1+|z|^2$ over $|z|\ge l$ against its law equals $(1+l^2+4\kappa t)e^{-l^2/(4\kappa t)}$. This bounds the absolute correction at $l=h_1$ and its negative part at $l=h_*$. For any sufficiently small $\delta>0$ with $h_1+\delta<h_*$ there is a fixed small closed ball of positive area near $h_1 n_1$, contained in $|z|<h_1+\delta$, on which $X>1$, $Y<1$ and the correction integrand has a strictly positive minimum. Choose the ball around a point slightly past $h_1 n_1$ in the same direction; the second projection is still strictly inside. That ball contributes at least $c_\delta t^{-1}e^{-(h_1+\delta)^2/(4\kappa t)}$. The negative part is exponentially smaller. This proves eventual positivity and sandwiches $-t\log R(t)$ between limiting bounds $h_1^2/(4\kappa)$ and $(h_1+\delta)^2/(4\kappa)$. Letting $\delta\downarrow0$ proves the rate, without subtracting positive and negative terms of the same exponential order.

**Inverse and range.** Extract $A$ as the limit of $H$, then $B$ as the limit of $(A-H)/\sqrt t$, then $C$ as the limit of $(H-A+B\sqrt t)/t$. With these exact values form $R$ and extract $D$. All limits may be taken on the given sequence. Put

$$ x=\frac{A}{2\sqrt D},\qquad y=\frac{\sqrt\pi B}{2}-x,\qquad v=\frac{\pi A C}{4xy}.$$

For true data these quantities are $a\sqrt\kappa,b\sqrt\kappa$ and $S(\theta)=\sin\theta+(\pi/2-\theta)\cos\theta$, respectively. The function $S$ decreases strictly from the excluded limit $\pi/2$ to $1$ because $S'(\theta)=-(\pi/2-\theta)\sin\theta$. Thus the angle is fixed even at a rectangle. Recover $\kappa=xy\sin\theta/A$, $a=x/\sqrt\kappa$ and $b=y/\sqrt\kappa$. A parallelogram is fixed up to isometry by these two ordered side lengths and the smaller angle.

For arbitrary proposed readings require the coefficient limits to exist and be finite, $A,B,C,D>0$, and the residual to be eventually positive on the sampled times. Require $x\ge y>0$, $1\le v<\pi/2$. Invert as above and check the exact clipped-overlap formula for the recovered candidate at **every supplied time**. These tests are necessary and sufficient: the inequalities construct a nondegenerate shape and diffusivity, and the final check reproduces the record. Agreement of limits alone does not validate an arbitrary remainder or values at later times.

**Conditional stability.** On a family with $a,b,\kappa$ in a fixed compact subinterval of $(0,\infty)$ and $\theta\ge\theta_0>0$, the algebraic recovery of $x,y,v$ from $A,B,C,D$ is uniformly Lipschitz (all denominators are separated from zero). For $\theta_0\le\alpha<\beta\le\pi/2$,

$$ S(\alpha)-S(\beta)=\int_\alpha^\beta (\pi/2-u)\sin u\,du\ \ge\ (\sin\theta_0)(\beta-\alpha)^2/2.$$

Consequently angular error is at most a constant times the square root of the maximum absolute error in the four invariants of two admissible shapes. The remaining reconstruction uses smooth formulas on compact sets with positive denominators and gives the same modulus of continuity for the full parameter vector (enlarge the constant for errors above one). Away from $\pi/2$, $|S'|$ is bounded below and all four parameters are Lipschitz. For sharpness keep $a>b>0$ and $\kappa$ fixed and vary $\theta$ from $\pi/2$ to $\pi/2-\epsilon$. The parameter distance is at least $\epsilon$, whereas the four invariant changes are all $O(\epsilon^2)$ by their formulas. If desired keep area fixed as well by scaling both new side lengths by $(\cos\epsilon)^{-1/2}=1+O(\epsilon^2)$; the conclusion persists. Hence no exponent greater than $1/2$ is uniformly valid on such a family.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.18), (3.2.20), (3.2.22) and (3.2.24), printed p. 111, for the planar heat equation, convolution and product Gaussian kernel. The retained-area formula, coefficients and first exponential correction, reconstruction, range test and stability from four invariants are deductions here.
