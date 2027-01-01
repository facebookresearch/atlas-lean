# Uniform shallow-water time and convergence after filtering

On $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$, write $z=(x,y)$ for position and $U=(v,h)$ for horizontal velocity
$v=(v_1,v_2)$ and scaled height perturbation $h$. For $r\ge 0$ use the periodic Sobolev norm

$$
\|U\|_{H^r}^2=\sum_{k\in\mathbb Z^2}(1+|k|^2)^r|\widehat U(k)|^2,
$$

with coefficients of $e^{ik\cdot z}$, $i^2=-1$, taken with normalized area measure. In the $F=1$ scaling on the
$f$-plane, the Rossby and Froude numbers both equal $\varepsilon>0$. Set

$$
L(v,h)=\big((-v_2,v_1)+\nabla h,\nabla\cdot v\big),\qquad
B(U,U)=\big((v\cdot\nabla)v,\nabla\cdot(hv)\big).
$$

Let $s\ge 5$ be an integer and fix real data $U_0\in H^s(\mathbb T^2;\mathbb R^3)$, allowing both slow and fast modes.
There are $T,C,\varepsilon_0>0$ depending only on $s$ and $\|U_0\|_{H^s}$ such that, for $0<\varepsilon\le\varepsilon_0$,

$$
\partial_t U^\varepsilon+\varepsilon^{-1}LU^\varepsilon+B(U^\varepsilon,U^\varepsilon)=0,
\qquad U^\varepsilon(0)=U_0
$$

has a unique solution of positive depth in $C([0,T];H^s)\cap C^1([0,T];H^{s-1})$.
It satisfies $1+\varepsilon h^\varepsilon\ge 1/2$ and $\sup_{0\le t\le T}\|U^\varepsilon(t)\|_{H^s}\le C$.

As $\varepsilon\downarrow 0$, the filtered fields $e^{(t/\varepsilon)L}U^\varepsilon(t)$ converge in
$C([0,T];H^{s-1})$ to the unique solution $A$ of the resonant equation

$$
\partial_t A+\lim_{R\to\infty}\frac1R\int_0^R
 e^{\tau L} B(e^{-\tau L}A,e^{-\tau L}A)\,d\tau=0,\qquad A(0)=U_0
$$

in $C([0,T];H^{s-1})\cap C^1([0,T];H^{s-2})$ with bounded $H^s$ norm. The average holds $A(t)$ fixed
and takes the limit in $H^{s-2}$. On every mode $k$, including $k=0$, the group $e^{-\tau L}$ acts by
$e^{-\tau L_k}$, where $L_k$ is obtained from $L$ by replacing $\nabla$ with $ik$.

## Depends on

- [Rotating shallow water on the f-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Slow and fast periodic modes](periodic-shallow-water-normal-modes.md)
- [Averaged equation and resonant triads](resonant-shallow-water-triads.md)

## Proof depends on

- [Symmetric hyperbolic systems](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/symmetric-hyperbolic-first-order-system.md) for the symmetry condition in the periodic local existence argument
- [Picard–Lindelöf](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md) for the finite Fourier systems
- [Parseval's identity](../../../Analysis/harmonic-analysis/fourier-series/finite-fourier-polynomials-on-the-two-dimensiona/parseval.md), the [Fourier product rule](../../../Analysis/harmonic-analysis/fourier-series/finite-fourier-polynomials-on-the-two-dimensiona/derivative-mul.md) and [binary lattice summability](../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/positive-definite-form-lattice-sums.md) for the Sobolev product and commutator estimates
- [Arzelà–Ascoli for sequences](../../../Topology/uniform-spaces/arzela-ascoli-for-sequences.md) for each Fourier coefficient
- [Gronwall's inequality](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md) for uniqueness

## Sources

- A. J. Majda and P. Embid, [*Averaging over Fast Gravity Waves for Geophysical Flows with Unbalanced Initial Data*](https://math.nyu.edu/inmemoriam/majda/pdfFiles/TheorCompFluidDyn%201998%20Majda%20Embid.pdf), Theoretical and Computational Fluid Dynamics 11 (1998), §1, p. 156, §1.1, pp. 157–159, (3)–(4) and (8)–(13), p. 159, (15)–(16), and p. 160, (20)–(23) (not read; unverified), for the periodic model, scaling and slow and fast profiles. The uniform time and Sobolev convergence statement are derived here.
