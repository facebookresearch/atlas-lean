# Annular conductivity tensors from two temperature modes

On the known annulus $R_0<r<R_1$, fix the orientation and origin of the angle $\theta$. Use $y=\log(r/R_0)$ and $L=\log(R_1/R_0)$. As **model hypotheses**, the steady equation is $\operatorname{div}(K\nabla u)=0$, and the matrix of $K$ in the orthonormal frame $(e_r,e_\theta)$ is

$$K(y)=\begin{pmatrix} a(y)&c(y)\\ c(y)&b(y)\end{pmatrix},\qquad a>0,\quad ab-c^2>0.$$

The entries are real smooth on $[0,L]$. The inner boundary obeys $\nu\cdot K\nabla u+\alpha u=0$ with unknown constant $\alpha\ge0$ and outward normal $\nu=-e_r$. Thus $\alpha=0$ is an insulated inner circle. There is no interior source. In two separate experiments impose $u(R_1,\theta)=\cos(j\theta)$ for the labeled integers $j=n,m$, $1\le n<m$. For each radius measure the complex angular coefficient

$$F_j(y)=\frac1\pi\int_0^{2\pi}u(R_0e^y,\theta)e^{-ij\theta}\,d\theta.$$

These are two spatial mode profiles, not temporal frequencies or just two boundary flux readings. They determine $K$ and $\alpha$ up to **one common positive factor**, including the signed off-diagonal entry $c$. One outer conormal amplitude fixes that remaining factor. Magnitudes $|F_n|,|F_m|$ alone have an additional arbitrary smooth angular shear. In contrast, a single complex mode is insufficient even with all coefficients fixed near both boundary circles.

Here is the range test and reconstruction. Require smooth nowhere-zero complex $F_j$ on $[0,L]$, with $F_j(L)=1$. Put $H_j=|F_j|$ and require that $-\operatorname{Im}(F'_j/F_j)/j$ be the same function $\eta$ for both modes. Require $H'_j(0)/H_j(0)=\rho$ independent of $j$, with $\rho\ge0$. With primes denoting derivatives in $y$, form

$$ w_j=\frac{H'_j}{j^2H_j},\qquad E_j=\frac{H''_j}{j^2 H_j},\qquad \Delta=w_n-w_m.$$

Require $\Delta>0$ on $(0,L]$. The functions

$$p=\frac{E_m-E_n}{\Delta},\qquad q=E_n+p w_n$$

must extend smoothly to $[0,L]$, with $q>0$ throughout. These tests are necessary and sufficient. For every $C>0$, and only thus, the coefficients are

$$a(y)=C\exp\!\left(\int_0^y p(s)ds\right),\qquad c=a\eta,\qquad b=a(q+\eta^2),\qquad \alpha=C\rho/R_0.$$

In particular the quotient defining $p$ is not evaluated as a raw ratio at an insulated endpoint. There $\Delta(y)=(m^2-n^2)q(0)^2y^3/3+O(y^4)$: its cubic zero is exact and gives no further free parameter.

## Depends on

- [Regular Sturm–Liouville equation](regular-equation.md): after removing an angular phase, the mode solves a regular Sturm–Liouville equation with positive leading coefficient $a$, weight $b-c^2/a$, zero potential and spectral parameter $-j^2$. The contact at the inner boundary uses the conormal derivative, not the radial derivative of the complex profile alone.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): first pass to log radius. Since $\nabla u=r^{-1}(u_y e_r+u_\theta e_\theta)$, multiplying the polar divergence by $r^2$ gives

$$\partial_y(a u_y+c u_\theta)+\partial_\theta(c u_y+b u_\theta)=0.$$

For the complex ansatz $F_j(y)e^{ij\theta}$ the equation becomes $(aF_j'+ijcF_j)'+ijcF_j'-j^2 bF_j=0$. The inner condition is $aF_j'+ijcF_j=R_0\alpha F_j$ at zero. Write $\phi(y)=\int_L^y c(s)/a(s)\,ds$ and $F_j=e^{-ij\phi}H_j$. The conormal expression becomes $e^{-ij\phi}aH_j'$. Differentiating it and adding the angular terms cancels the terms in $ijH_j'$ and leaves

$$(aH_j')'=j^2 d H_j,\qquad d=b-c^2/a>0,\qquad a(0)H_j'(0)=R_0\alpha H_j(0),\quad H_j(L)=1.$$

To construct the solution, start a real initial-value solution $h$ with $h(0)=1$, $a(0)h'(0)=R_0\alpha$. Its state $(h,ah')$ solves a homogeneous linear system with continuous coefficients on $[0,L]$ (extend them constantly past the endpoints to apply the linked existence and uniqueness theorem). Smoothness on the interval follows from the equation. As long as $h>0$, the quantity $ah'$ is strictly increasing, so $h$ is nondecreasing and cannot have a first zero. In fact $h'>0$ on $(0,L]$. Divide by $h(L)>0$ to obtain the unique $H_j$, positive throughout. The real part of the phased ansatz now solves the stated experiment and has complex coefficient exactly $F_j$. For uniqueness of the PDE, integrate by parts for the difference of two solutions: its outer value vanishes and the inner boundary term is minus $\alpha$ times the boundary integral of its square. Its nonnegative conductivity energy must vanish, so it is constant, hence zero. This construction justifies using the measured magnitudes as the positive radial solutions and gives $\eta=c/a$ with no phase-unwrapping ambiguity.

**Why the inverse separates the coefficients.** In the true model put $p=a'/a$ and $q=d/a$. Dividing the radial equation by $j^2 a H_j$ gives $E_j+p w_j=q$. Also $w'_j=q-pw_j-j^2 w_j^2$, and $w_j(0)=\rho/j^2$ for $\rho=R_0\alpha/a(0)$. Subtracting the equations yields

$$\Delta'+[p+n^2(w_n+w_m)]\Delta=(m^2-n^2)w_m^2.$$

The integrating factor is positive. At zero $\Delta(0)=\rho(1/n^2-1/m^2)\ge0$, and $w_m>0$ for positive $y$ by the preceding initial-value argument. Therefore $\Delta(y)>0$ at every positive $y$. When $\rho=0$, $w'_j(0)=q(0)$ so $w_m(y)=q(0)y+O(y^2)$. The integrating factor normalized to one at zero is $1+O(y)$; integrating the right side and dividing by this factor gives the asserted cubic expansion. When $\rho>0$ the quotient is already nonsingular at zero. Thus subtracting the two equations $E_j+p w_j=q$ recovers exactly the displayed $p$ and $q$, including their limits for realizable data.

**Sufficiency and calibrations.** Conversely use the tested $p,q,\eta,\rho$ and any $C>0$ in the reconstruction. The matrix has determinant $a^2 q>0$. The two identities $E_j+p w_j=q$ give both radial equations, first on $(0,L]$ and then at zero by smoothness. The common initial slope gives the inner Robin condition. The unit complex factor $F_j/H_j$ has logarithmic derivative $ij(-\eta)$ and value one at $L$, hence equals $\exp(-ij\int_L^y\eta)$ throughout. Thus the reconstructed tensor produces both observed fields. Necessity leaves only the constant $C$, and scaling the contact along with the tensor indeed changes neither field.

At the outer circle the $j$-th complex coefficient of the outward conormal $e_r\cdot K\nabla u$ is $a(L)H'_j(L)/R_1$, real and strictly positive. It is a known positive multiple of $C$, so a calibrated reading for either mode fixes the scale; the physical outward heat flux has the opposite sign under the convention $-K\nabla u$. With magnitudes only, apply all the amplitude tests just given (including $H_j(L)=1$), but omit the phase test and choose **any** smooth real $\eta$. With $a,q,\rho$ reconstructed as before, every choice gives the prescribed magnitudes and the only missing freedom besides scale is that shear.

**One-mode obstruction.** Begin with any admissible model and keep the single observed mode $n$. Perturb $a$ to $\widetilde a=e^h a$, where $h$ is a nonconstant real smooth function compactly supported in $(0,L)$ and small in $C^1$. Keep $\eta$ and $\rho$; use $\widetilde p=p+h'$ and $\widetilde q=q+h'w_n$. Positivity of $\widetilde q$ holds since $q$ has positive minimum and $w_n$ is bounded. The same $H_n$ satisfies $E_n+\widetilde p w_n=\widetilde q$. Set $\widetilde c=\widetilde a\eta$, $\widetilde b=\widetilde a(\widetilde q+\eta^2)$ and keep $\alpha$. The radial equation and both boundary conditions for the original phased mode still hold. These tensors are not constant multiples, yet agree near both endpoints, have the same contact and yield the same entire complex mode and its outer conormal. This shows why one profile cannot in general replace two.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for scalar heat flux and its balance law; §6.4.1, (6.4.1), (6.4.3)–(6.4.9), printed pp. 226–227, for the isotropic polar equation and separated modes, with the remark on two annulus boundaries on printed p. 228. The rotation-equivariant tensor and Robin contact are hypotheses of the model here. The shear removal, two-profile inverse and its range and nonuniqueness statements are deductions here.
