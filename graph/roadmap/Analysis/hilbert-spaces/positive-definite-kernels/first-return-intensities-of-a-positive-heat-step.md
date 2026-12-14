# First-return intensities of a positive heat step

Let $H\ge0$ be self-adjoint, $h>0$ known, $T=e^{-hH}$ and $v$ a unit vector. After each step keep only the component perpendicular to $v$ if testing for a later return; do not renormalize it. Write $Q=I-v\langle v,\cdot\rangle$ with the inner product linear in the second slot. The observations are the squared moduli

$$p_n=\left|\langle v,T(QT)^{n-1}v\rangle\right|^2,\qquad n\ge1.$$

These are first-return **intensities** of a contraction, not the unrestricted moments $\langle v,T^nv\rangle$ or a distribution normalized to have sum one. They determine the spectral probability law of $H$ in $v$, but not the generator on unobserved reducing subspaces.

**Exact range.** Require all $p_n$ finite real and nonnegative. Set $c_n=\sqrt{p_n}$, $a=c_1$ and $d_k=c_{k+2}$ for $k\ge0$. Require $a\in[0,1]$ and require $(d_k)$ to be the moments of a finite positive measure $\nu$ on $[0,1]$; the finite-difference test below uses only the data. The measure is unique and need not be normalized. Define, for $e=0,1$,

$$ I_e=\int |s-e|^{-1}\,d\nu(s),\qquad J_e=\int |s-e|^{-2}\,d\nu(s).$$

An atom at the singular endpoint gives an infinite integral, and for the zero measure the integrals are zero. The remaining conditions are

$$I_0\le a,\qquad I_1\le1-a,\qquad \text{and}\qquad (I_0<a\ \text{or}\ J_0=\infty).$$

The first two inequalities alone give the range for an arbitrary positive contraction $0\le T\le I$. The last condition excludes an **eigenvalue** of zero in the visible model, not spectrum accumulating at zero. The positive-contraction law in $v$ has mass $(1+J_0)^{-1}$ at zero when $I_0=a$ and $J_0<\infty$, and zero otherwise. Its mass at one is $(1+J_1)^{-1}$ when $I_1=1-a$ and $J_1<\infty$, and zero otherwise. For a heat step this latter mass is the probability of zero energy. In particular a return amplitude zero at every step is not a heat record for a unit vector, whereas $p_1=1$, $p_n=0$ for $n>1$ is one.

## Depends on

- [Moment sequences of positive measures on the cube](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/is-positive-moment-configuration.md): the excursion moments $d_k$ refer to one variable and the **restricted** measure on the closed unit interval. Here $d_0=p_2^{1/2}$ is its total mass; it may vanish. The energy law is a different measure, a probability associated with the unit vector.

## Proof depends on

- [Hausdorff positivity criterion](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/hausdorff-positivity.md): in one variable the required moment test is $\sum_{j=0}^l(-1)^j\binom lj d_{k+j}\ge0$ for all $k,l\ge0$. For moments this quantity integrates $s^k(1-s)^l$; sufficiency is Hausdorff positivity (the backward difference at index $k+l$ in the linked convention). The restricted measure is unique by [Hausdorff moment determinacy on \[0, 1\]](../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md), including its total mass from $d_0$.

To explain why this test appears, decompose the space as $\mathbb C v\oplus v^\perp$, put $u=QTv$ and let $S=QT|_{v^\perp}$. Then $a=\langle v,Tv\rangle\ge0$ and $0\le S\le I$. From the second step onward the first-return amplitude is $\langle u,S^{n-2}u\rangle\ge0$. Indeed after $n-1$ misses the surviving vector is $S^{n-2}u$. Thus the measured square roots really are the amplitudes, and $\nu$ is the scalar spectral measure of $S$ in $u$. The closed span of $S^ku$ identifies with $L^2(\nu)$ by sending $S^ku$ to $s^k$: this preserves inner products by the moments. To see that the image is dense even for singular $\nu$, let $b\in L^2(\nu)$ be orthogonal to every monomial. Since $\nu$ is finite, $b\in L^1(\nu)$. The positive and negative parts of $(\operatorname{Re} b)\,d\nu$ have identical moments and are equal by the preceding determinacy result. The same holds for the imaginary part, so $b=0$ almost everywhere. With $e_*=(1,0)$ as marked vector the visible operator must be the block operator on $\mathbb C\oplus L^2(\nu)$ given by

$$T_*(z,f)=\left(az+\int f\,d\nu,\ z\mathbf1+sf\right).$$

This bounded self-adjoint operator has the requested amplitudes once it is a positive contraction. Also $e_*$ is cyclic: $T_*e_*-ae_*=(0,\mathbf1)$, and from $(0,s^k)$ another application, followed by subtracting a multiple of $e_*$, gives $(0,s^{k+1})$. Thus this is the minimal cyclic realization, unique up to a unitary carrying the marked vector to the marked vector. Any actual realization contains this reducing subspace (its orthogonal complement is invariant by self-adjointness). Its least dimension is $1+\dim L^2(\nu)$: one plus the number of support points for finite support, and countably infinite otherwise. For $\nu=0$ the second summand is zero.

**Block inequalities at both endpoints.** The quadratic form of $T_*$ is $a|z|^2+2\operatorname{Re}(\bar z\int f\,d\nu)+\int s|f|^2d\nu$. For necessity take $z=1$, $f=-(s+\epsilon)^{-1}$, obtaining $a\ge\int(s+2\epsilon)/(s+\epsilon)^2\,d\nu$. Letting $\epsilon\downarrow0$ gives $a\ge I_0$ by monotone convergence. For $I-T_*$ the cross term has opposite sign: take $f=(1-s+\epsilon)^{-1}$ instead to get $1-a\ge I_1$. In particular $\nu$ charges neither endpoint. Conversely weighted Cauchy–Schwarz gives $|\int f\,d\nu|^2\le I_0\int s|f|^2d\nu$ and the analogous bound with $1-s$. Completing a scalar square proves both forms nonnegative. This establishes the entire closed-contraction test.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): to obtain the atom formulas, solve the endpoint eigenvalue equations in the minimal model. For $T_*(z,f)=0$, the second component forces $f=-z/s$ almost everywhere; $z=0$ would force $f=0$ since $\nu(\{0\})=0$. A nonzero solution therefore exists exactly when $J_0<\infty$ and $a=I_0$, the first component equation. Its eigenspace is spanned by $(1,-1/s)$, so the squared projection length of $e_*$ is $1/(1+J_0)$. At eigenvalue one the corresponding vector is $(1,1/(1-s))$ and the first component requires $1-a=I_1$, giving the stated weight. The same calculation on the zero measure uses the zero vector in $L^2(\nu)$.

The heat multiplier of a nonnegative self-adjoint operator has no kernel since $e^{-hE}>0$ for every finite energy $E$. Conversely, for an injective positive contraction, the spectral calculus defines $H_*=-h^{-1}\log T_*$ as a densely defined nonnegative self-adjoint operator: use $-h^{-1}\log s$ for $s>0$, assigning any finite value at zero since the zero spectral projection vanishes. Spectral truncations to $s\ge1/m$ increase strongly to the identity, and $e^{-hH_*}=T_*$. This proves the extra condition for heat realizability; an unobserved summand cannot remove an eigenvalue in the minimal model.

**Recovery of the law.** Use the spectral law of the displayed block at $e_*$. Explicitly its Cauchy transform for $\operatorname{Im}z\ne0$ is

$$\big\langle e_*,(T_*-zI)^{-1}e_*\big\rangle=\left(a-z-\int (s-z)^{-1}d\nu(s)\right)^{-1}.$$

This follows by solving the second component of $(T_*-zI)(w,f)=e_*$ for $f=-w/(s-z)$ and substituting in the first. The expansion at infinity gives all ordinary moments, which determine the probability on $[0,1]$ by polynomial approximation. Equivalently its time moments $m_0=1$, $m_n=\langle e_*,T_*^ne_*\rangle$ satisfy $m_n=\sum_{j=1}^n c_j m_{n-j}$: expand the same transform at infinity or split an unrestricted path at the first projection onto the marked line. For an admissible heat record push this uniquely determined probability forward by $s\mapsto-h^{-1}\log s$ on $(0,1]$ to obtain the energy law, with no missing mass.

**An attained boundary with zero in the continuous spectrum.** Take $d\nu(s)=s\,\mathbf1_{(0,1/2)}(s)\,ds$ and $a=1/2$. Then $I_0=1/2$, $J_0=\infty$, and $I_1=\log 2-1/2<1-a$. The data are $p_1=1/4$ and $p_{k+2}=[2^{-(k+2)}/(k+2)]^2$. They pass the test despite equality in the lower bound. The heat step is injective but not bounded below: normalized functions supported in $(0,\epsilon)$ in its second summand have Rayleigh quotient at most $\epsilon$. A positive self-adjoint contraction with these properties has zero in its continuous spectrum (its range is dense, but a bounded inverse would bound it below). Hence its nonnegative generator is unbounded. Replacing the same lower equality by one with finite $J_0$ would instead create a genuine zero-heat atom and make the record impossible. This is why requiring strict inequality at the lower face would discard valid first-return records.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and scalar norm and expectation identities; (3.35), (3.37)–(3.38), printed pp. 105–106, for the cyclic subspace and its multiplication model. The intensity range, endpoint exclusion and masses, first-return reconstruction and limiting-face example are deductions here.
