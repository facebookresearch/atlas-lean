# Energy conservation for a half-line wave with an imaginary boundary coefficient

Let $c>0$, $\alpha\in\mathbb R$, and let $u$ be a complex classical solution of $u_{tt}=c^2u_{xx}$ on the half-line $x>0$ over a time interval, with first derivatives continuous up to $x=0$. Impose $u_x(0,t)=i\alpha u_t(0,t)$. If the wave energy is finite at one time, it has the same finite value at every time in the interval:

$$E(t)=\frac12\int_0^\infty\bigl(|u_t(x,t)|^2+c^2|u_x(x,t)|^2\bigr)\,dx.$$

If $\alpha\ne0$, the boundary condition relates the two traces without forcing either one to vanish. If $\alpha=0$, it is the Neumann condition $u_x(0,t)=0$.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): a classical solution has continuous derivatives of order two in the interior, componentwise for its real and imaginary parts.

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): set $P=u_t+cu_x$ and $Q=u_t-cu_x$. Equality of mixed partials, applied to each real component, and the wave equation give $P_t-cP_x=0$ and $Q_t+cQ_x=0$. The boundary law gives $P(0,t)=(1+ic\alpha)u_t(0,t)$ and $Q(0,t)=(1-ic\alpha)u_t(0,t)$, so their moduli agree since $c\alpha$ is real.
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): along the straight characteristics the derivatives of $P$ and $Q$ vanish by the chain rule on each real component. For $s<t$ put $h=c(t-s)$. Thus $P(x,t)=P(x+h,s)$ for all $x\ge0$, and $Q(x,t)=Q(x-h,s)$ for $x\ge h$. When $0\le x<h$, going back along the $Q$ characteristic reaches the wall at time $t-x/c$. The modulus there equals that of $P$, whose characteristic reaches position $h-x$ at time $s$. Hence $|Q(x,t)|=|P(h-x,s)|$. Edge evaluations follow by trace continuity.
- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md): the parallelogram identity gives $4E(t)=\int_0^\infty(|P|^2+|Q|^2)(x,t)\,dx$. Translation on the $P$ integral gives its time-$s$ mass on $[h,\infty)$; the $Q$ integral on $[h,\infty)$ gives all the time-$s$ mass of $Q$. Reflection $x\mapsto h-x$ on the remaining interval gives exactly the time-$s$ mass of $P$ on $[0,h]$. Adding proves $E(t)=E(s)$ as nonnegative integrals, without passing a pointwise flux to infinity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=101), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.7, Problem 4, printed p. 91. Conservation of the complex wave energy with this boundary condition and real parameter is posed as an exercise in Problem 4; the characteristic proof above handles the unbounded spatial end.
