# Binding thresholds for a planar rank-one attraction

Let $0\ne g\in C_c^\infty(\mathbb R^2;\mathbb C)$ be a momentum profile. In $L^2(\mathbb R^2,dp)$ consider the planar free Laplacian in angular Fourier coordinates with the attractive perturbation

$$
 (H_\lambda u)(p)=|p|^2u(p)-\lambda g(p)\langle g,u\rangle,\quad D(H_\lambda)=\{u\in L^2:|p|^2u\in L^2\},\quad\lambda\ge0.
$$

Define $f(s)=\tfrac12\int_{S^1}|g(\sqrt s\,\omega)|^2\,d\omega$ for $s\ge0$, using ordinary arclength, $I(E)=\int_0^\infty f(s)/(s+E)\,ds$ for $E>0$, and $\lambda_c=1/I(0+)$ with $1/\infty=0$. There is negative spectrum exactly for $\lambda>\lambda_c$; it consists of a single simple eigenvalue $-E$, with $I(E)=1/\lambda$. Its approach to zero is as follows:

1. **Nonzero value at the origin.** If $g(0)\ne0$, put $A=\pi|g(0)|^2$, $C=\int_0^\infty [f(s)-A\mathbf1_{(0,1)}(s)]\,ds/s$, and $e_0=\exp((C-1/\lambda)/A)$. Then $\lambda_c=0$ and $E=e_0[1+O_g(e_0(1+|\log e_0|))]$ as $\lambda\downarrow0$. In particular the prefactor of $e^{-1/(A\lambda)}$ is $e^{C/A}$, for the specified cutoff at $s=1$.
2. **Nonzero linear term.** If $g(0)=0$ and $\nabla g(0)\ne0$, then $\lambda_c>0$. Set $h=1/\lambda_c-1/\lambda$ and $B=(\pi/2)(|\partial_1 g(0)|^2+|\partial_2 g(0)|^2)$. As $\lambda\downarrow\lambda_c$ from above, $h=B E\log(1/E)+O_g(E)$, so $E\sim h/[B\log(1/h)]$. At $\lambda_c$ there is no zero eigenvector.
3. **Vanishing value and gradient.** If $g(0)=0$ and $\nabla g(0)=0$, then $\lambda_c>0$. Put $D=\int_0^\infty f(s)\,ds/s^2$. One has $0<D<\infty$ and $E=h/D+O_g(h^2(1+|\log h|))$ as $\lambda\downarrow\lambda_c$ from above. At $\lambda_c$, zero **is** a simple eigenvalue, with momentum eigenfunction $g(p)/|p|^2$ up to scalar multiple. This includes profiles vanishing on a neighborhood of zero.

The remainders are uniform over sufficiently small positive $E$ (or the indicated coupling range) for the fixed profile; no uniformity through a change of vanishing order is asserted.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md): under the unitary angular-frequency Fourier transform, multiplication by $|p|^2$ on the displayed domain represents $-\Delta$ on $H^2(\mathbb R^2)$. The perturbing profile in this statement is already in momentum coordinates, so its norm and the integrals use $dp$ with no extra transform factor.
- [Spectrum of the operator $z \mapsto \langle y, z \rangle\,x$ on a Hilbert space](../../spectral-theory/spectrum-of-rank-one-operators/spectrum-rank-one.md): the inner product is linear in its second argument. The rank-one operator $u\mapsto g\langle g,u\rangle$ is bounded, self-adjoint and nonnegative; the minus sign makes it attractive.

## Proof depends on

- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md): adding the bounded self-adjoint perturbation preserves self-adjointness on the free domain: in the adjoint-domain test its bounded functional can be subtracted, leaving precisely the free adjoint-domain test. For $E>0$ write $R_E$ for multiplication by $(|p|^2+E)^{-1}$, the bounded inverse of $H_0+E$. Solving $(H_\lambda+E)u=v$ gives $u=R_Ev+\lambda R_Eg\langle g,u\rangle$. Pair with $g$: the scalar denominator is $1-\lambda\langle g,R_Eg\rangle$. If it is nonzero this formula yields a bounded inverse into the operator domain; if it vanishes, $R_Eg$ spans the kernel. Polar coordinates $s=|p|^2$ identify $\langle g,R_Eg\rangle=I(E)$.
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): $I(E)>0$ decreases strictly, since $f\ge0$ has nonzero integral. It is continuous on $(0,\infty)$ by domination locally by a constant times $f$, tends to zero at infinity, and increases to $\int f(s)ds/s$ as $E\downarrow0$. This proves the negative-spectrum criterion and uniqueness for every coupling including $\lambda=0$. In each binding regime the inverse equation forces $E\downarrow0$ as the coupling approaches its critical value from above.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): compute the low-energy density by angular averaging. Taylor-expand the smooth function $|g(p)|^2$ at $p=0$ through degree three on $|p|\le1$. Odd terms integrate to zero by $\omega\mapsto-\omega$. The fourth-order remainder is bounded by a constant times $s^2$, uniformly in angle, from the supremum of the fourth derivatives on the unit disk. Thus $f(s)=A+O_g(s)$ for $0<s\le1$. If $g(0)=0$, the quadratic term of $|g|^2$ is $|\nabla g(0)\cdot p|^2$. Since $\int_{S^1}\omega_i\omega_j\,d\omega=\pi\delta_{ij}$, we obtain $f(s)=Bs+O_g(s^2)$, including $B=0$ when the gradient vanishes. Hence $I(0+)=\infty$ exactly in the first case. The angular integrals are finite and the radial integrals below are either positive or absolutely convergent after the displayed subtractions.

For the error estimates use the following elementary bound. If $v(s)=a+O(Ks)$ on $(0,1)$, in the sense $|v(s)-a|\le Ks$, and $\int_1^\infty |v(s)|ds/s<\infty$, put $C_v=\int_0^\infty(v(s)-a\mathbf1_{(0,1)}(s))ds/s$. Then

$$
 \int_0^\infty\frac{v(s)}{s+E}\,ds=a\log(1/E)+C_v+R_v(E),\quad
 |R_v(E)|\le |a|E+KE\log((1+E)/E)+E\int_1^\infty |v(s)|\,ds/s^2.
$$

Indeed integrate the constant on $(0,1)$ explicitly, using $\log(1+E)\le E$. On the remaining terms subtract $1/s$ from $1/(s+E)$: its magnitude is $E/[s(s+E)]$, yielding the indicated bounds on the two integration ranges. For $v=f$, $a=A>0$, this proves convergence of $C$ and $\log(E/e_0)=R_f(E)/A$. The right side tends to zero uniformly as $E\downarrow0$, hence eventually $e_0/2\le E\le2e_0$. Substituting that comparison into the bound and exponentiating proves the stated relative prefactor error.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): in both finite-threshold cases $h=I(0+)-I(E)=E\int_0^\infty f(s)/[s(s+E)]\,ds$. For $B>0$ apply the preceding estimate to $v=f/s$, $a=B$. This gives $h/E=B\log(1/E)+C_{f/s}+O_g(E(1+|\log E|))$, in particular the claimed $O_g(E)$ error in $h$. Since $h/[E\log(1/E)]\to B>0$, taking logarithms gives $\log(1/h)/\log(1/E)\to1$ and the stated equivalent follows. When $f=O_g(s^2)$ at zero, $D$ is finite and positive and dominated convergence gives $h/E\to D$. More precisely

$$
 0\le DE-h=E^2\int_0^\infty\frac{f(s)}{s^2(s+E)}\,ds
 \le E^2\left(K_2\log((1+E)/E)+\int_1^\infty f(s)\,ds/s^3\right),
$$

where $K_2=\sup_{0<s\le1}f(s)/s^2$. Since $h/E\to D>0$, eventually $D/2\le h/E\le D$ and this estimate gives the claimed error for $E$ in terms of $h$. All the bounds hold simultaneously for $0<E\le1/2$ before the final inversions. Their constants use only the displayed radial integrals, the Taylor bounds on the unit disk and the nonzero leading coefficient ($A,B$ or $D$) involved in the inversion; the smallness thresholds may depend on those quantities as well.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): finally at energy zero the equation reads $|p|^2 u(p)=\lambda\langle g,u\rangle g(p)$, with the pairing defined by the $L^2$ inner product. If its scalar right-hand coefficient vanishes then $u=0$, since $\{p=0\}$ is null. Otherwise $u$ is a multiple of $g/|p|^2$. This belongs to $L^2$ exactly when $\int f(s)ds/s^2<\infty$; if it does then it lies in the operator domain because multiplication by $|p|^2$ gives $g$. The scalar pairing is absolutely convergent by Cauchy–Schwarz, and substitution requires and suffices that $\lambda I(0+)=1$. For $A>0$ or $B>0$ the square integral diverges by the low-energy expansion; for $A=B=0$ it is $D$. This proves all zero-mode assertions, and excludes a zero eigenvalue at any other coupling.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §7.3, (7.31)–(7.34), printed p. 198, for the free operator, its Fourier domain and free spectral measure. Computing the resolvent of a rank-one perturbation is posed as an exercise in §6.1, Problem 6.4, printed p. 160; the scalar denominator used here is derived above. The three coupling laws, the finite-part prefactor and detachment constants, and the classification of critical zero eigenvectors are deductions here.
