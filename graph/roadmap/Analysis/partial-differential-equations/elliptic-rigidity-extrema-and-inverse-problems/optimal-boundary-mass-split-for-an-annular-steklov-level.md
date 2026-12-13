# Optimal boundary mass split for an annular Steklov level

On the round annulus $1<r<e^L$ with $L>0$, assign boundary measures $p\,d\theta$ on the inner circle and $(1-p)\,d\theta$ on the outer circle, $0<p<1$. These are **masses per unit angle**: the total boundary mass is $2\pi$, independent of the radii. For a real smooth function $u$ on the closed annulus with traces $v_0,v_L$, set

$$
 \mathcal E(u)=\int |\nabla u|^2\,dA,\qquad \mathcal B_p(u)=\int_0^{2\pi}\big(p v_0^2+(1-p)v_L^2\big)\,d\theta.
$$

The first positive weighted Steklov level $\sigma_1(L,p)$ is the infimum of $\mathcal E(u)/\mathcal B_p(u)$ over nonzero boundary traces with $\int_0^{2\pi}(p v_0+(1-p)v_L)\,d\theta=0$. Set $k=p(1-p)$ and $C=\coth L$. This infimum is attained, and

$$
 \sigma_1(L,p)=\min\!\left\{\frac{1}{Lk},\ \frac{2}{C+\sqrt{C^2-4k}}\right\}.
$$

The first entry is radial and the second is the first angular level. The minimizing space is radial (dimension one) or first angular (dimension two over $\mathbb R$) according to which entry is strictly smaller, and their direct sum in case of equality.

Let $t_*>0$ be the unique solution of $t_*\tanh t_*=1$, and set $L_*=2t_*$. At each fixed modulus the maximizing mass splits and values are exactly

$$
 \begin{array}{c|c|c}
  &\text{maximizing splits}&\max_p\sigma_1(L,p)\\ \hline
 0<L\le L_* &p=1/2&2\tanh(L/2)\\
 L>L_* &p(1-p)=(L\coth L-1)/L^2&1/(\coth L-1/L).
 \end{array}
$$

For $L>L_*$ the equation gives two distinct maximizing splits, exchanged by swapping the boundary masses. Over all $L>0$ and $0<p<1$, the unique maximum is $2/t_*$, attained at $L=L_*,p=1/2$. Only densities constant on each component are varied here, not arbitrary boundary weights or metrics.

## Depends on

- [Green's first identity](../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): for a harmonic $u$ the numerator is its boundary pairing with its outward normal derivative. With $x=\log r$, the numerator is exactly $\int_0^L\int_0^{2\pi} (u_x^2+u_\theta^2)\,d\theta\,dx$: the factor $r^2$ in the area element cancels $r^{-2}$ in the squared gradient. The outward fluxes per unit angle are $-u_x(0,\theta)$ and $u_x(L,\theta)$, so the corresponding Steklov equations equate these to $\sigma p v_0$ and $\sigma(1-p)v_L$ respectively.

## Proof depends on

- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): expand on every circular section in the real orthonormal basis consisting of the constant and the sine/cosine functions. Orthogonality and Parseval express the energy as the sum of $\int_0^L ((U^\prime)^2+n^2 U^2)\,dx$ for the mode coefficients $U$ of frequencies $n\ge0$, and the boundary mass as the sum of $pA^2+(1-p)D^2$ with $A=U(0)$ and $D=U(L)$. Smoothness permits differentiating the coefficient integrals in $x$; angular differentiation gives the factor $n$ by integration by parts. The sums of nonnegative terms integrate by monotone convergence. The weighted mean constraint applies only to the constant mode, where it reads $pA+(1-p)D=0$.

For any prescribed $A,D$, the least-energy mode is the solution of $U^{\prime\prime}=n^2U$ with those endpoints: subtract this solution from a competitor and integrate by parts, so the mixed energy term vanishes and the residual energy is nonnegative, zero only for zero residual (also for $n=0$, by its zero endpoints). At $n=0$ the linear interpolant has energy $(D-A)^2/L$ and the mean constraint gives $pA^2+(1-p)D^2=k(D-A)^2$. The radial level is therefore $1/(Lk)$, attained in dimension one.
- [Complex hyperbolic sine](../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-hyperbolic-sine.md): for $n\ge1$ the two-end interpolant is $U(x)=[A\sinh(n(L-x))+D\sinh(nx)]/\sinh(nL)$. Evaluate its energy as $[UU^\prime]_0^L$. On the column $(A,D)^{\mathsf T}$ the quadratic form has matrix

$$
 M_n=n\begin{pmatrix}\coth(nL)&-1/\sinh(nL)\\-1/\sinh(nL)&\coth(nL)\end{pmatrix},\qquad W=\operatorname{diag}(p,1-p)
$$

with $W$ the boundary form. The smaller generalized eigenvalue is the smaller root of $k\sigma^2-n\coth(nL)\sigma+n^2=0$, since $\coth^2 z-1/\sinh^2z=1$. The roots are distinct: $\coth^2(nL)>1\ge4k$. At $n=1$ rationalizing the smaller root gives the second entry in the minimum above.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): to exclude all higher modes, note that every $M_n$ has the same ordinary eigendirections $(1,1)$ and $(1,-1)$, with eigenvalues $n\tanh(nL/2)$ and $n\coth(nL/2)$. Both increase strictly with $n$ even as a positive real variable: $z\tanh z$ has positive derivative, and the derivative of $z\coth z$ has numerator $\sinh z\cosh z-z>0$ for $z>0$, since this numerator starts at zero and has derivative $2\sinh^2z$. Hence $M_n-M_1$ is positive definite for every $n>1$. Minimizing the forms on the compact ellipse $v^{\mathsf T}Wv=1$ shows their least generalized eigenvalues are strictly larger than for $n=1$. The eigenvalue minimization here is ordinary orthogonal diagonalization of $W^{-1/2}M_nW^{-1/2}$ in two real dimensions. No comparison of unequal weights using unweighted eigenvectors is required. Summing the mode inequalities now proves the lower bound for arbitrary competitors, including modes with both boundary values zero. Single harmonic interpolants attain each candidate. Equality forces all modes of strictly greater level to vanish and each remaining mode to attain its own minimum. The first angular boundary eigendirection is simple but occurs once for sine and once for cosine, proving the stated multiplicities.

For fixed $L$, the first angular branch $2/(C+\sqrt{C^2-4k})$ is strictly increasing for $0<k\le1/4$; the radial branch $1/(Lk)$ strictly decreases from infinity. At $k=1/4$ the branches have values $2\tanh(L/2)$ and $4/L$. Since $t\tanh t$ increases strictly from zero to infinity, the former is no larger exactly for $L\le L_*$. Then the minimum is maximal only at $k=1/4$, with a tie of the two levels there only at $L=L_*$. For $L>L_*$ exactly one crossing occurs before $k=1/4$, and the minimum increases before it and decreases after it. Substituting $1/(Lk)$ in the angular quadratic at that crossing gives $k=(L\coth L-1)/L^2$ and the claimed common value. Existence and uniqueness of the crossing already ensure the smaller root was used and $0<k<1/4$.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): the optimum on the short-modulus branch increases strictly with $L$. On the long-modulus branch its positive denominator $\coth L-1/L$ increases strictly too: its derivative is $1/L^2-1/\sinh^2 L>0$, since $\sinh L>L$ for $L>0$. Its reciprocal therefore decreases strictly. The long-branch formula approaches the short-branch value at $L_*$ because the two eigenvalues there coincide and substituting their common value in the quadratic gives the same crossing formula with $k=1/4$. The unique joint optimizer and its value now follow from $\tanh t_*=1/t_*$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=236), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.1), (6.4.3)–(6.4.5), printed pp. 226–227, for the polar equation and radial/angular separation; the annulus observation on printed p. 228 and Remark 6.B.1(a), printed p. 245, for retaining both radial powers and the logarithmic solution. The coupled boundary forms, the first-level and multiplicity formula, and both mass-split and modulus optimizations are deductions here.
