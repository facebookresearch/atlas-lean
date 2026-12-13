# Optimal radial coatings for angular boundary flux

Fill the unit disk with two isotropic materials of conductivities $0<l<h$, in finitely many concentric layers. The number of layers is unrestricted and no minimum thickness is assumed. Prescribe the ordinary area fraction $0<f<1$ occupied by $h$. For an integer $n\ge1$, write $\lambda_n$ for the outward boundary current coefficient when the prescribed voltage is $\cos(n\theta)$: the current is $\lambda_n\cos(n\theta)$. The sine mode has the same eigenvalue. Here $n$ labels angular frequency, not a position in an eigenvalue list with multiplicities.

Put $d=(h-l)/(h+l)$. Then every design satisfies

$$ n l\frac{1+d f^n}{1-d f^n}=:\lambda_n^-\ \le\ \lambda_n\ \le\ \lambda_n^+:=n h\frac{1-d(1-f)^n}{1+d(1-f)^n}.$$

A high-conductivity **core** of radius $\sqrt f$ minimizes all the modes simultaneously. A high-conductivity **outer shell** beginning at radius $\sqrt{1-f}$ maximizes them simultaneously. Even equality for one positive mode forces the corresponding design up to area zero. For the dipole these values are the classical coated-disk bounds.

**Quantitative distinction between the dipole and higher modes.** Use $s=r^2\in[0,1]$, so interval length in $s$ equals area divided by $\pi$. Write $F$ for the high material, $F_-=[0,f]$, $F_+=[1-f,1]$, and $\varepsilon_\pm=|F\mathbin{\triangle}F_\pm|/2$. For fixed $l,h,f,n$ there are strictly positive constants independent of the number of layers such that

$$\lambda_n^+-\lambda_n\ \ge c_+\varepsilon_+^{\,q_n},\qquad \lambda_n-\lambda_n^-\ \ge c_-\varepsilon_-^{\,q_n},\qquad q_1=3,\quad q_n=2\ (n\ge2).$$

Neither exponent can be lowered. At either optimal interface, interchanging two neighboring shells of equal small area gives a deficit of order exactly $\varepsilon^{q_n}$, with the other parameters fixed.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](../../partial-differential-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/dirichlet-to-neumann-map.md): the outward current convention is $k\partial_\nu u$ for conductivity $k$, defined in general by the weak energy pairing with an extension of the test boundary voltage. We work only with the indicated angular eigenfunctions for which the outer flux is classical.

## Proof depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](../../partial-differential-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/conductivity-equation-dirichlet-problem.md): boundedness and strict positivity of the conductivity give uniqueness of the weak Dirichlet solution. Construct it for the cosine input by $u=U(r)\cos(n\theta)$ up to a scalar normalization. On a single material layer the separated equation is $(rkU')'=n^2 kU/r$, and $U$ is a combination of $r^n,r^{-n}$; the regular core uses $U=r^n$. Match $U$ and $rkU'$ at each interface. Two linearly independent powers at a positive radius give a unique continuation for the specified matching values. Starting from the core, $U>0$ and $rkU'>0$ persist at positive radii: as long as $U>0$ the flux derivative is positive, so $U$ stays increasing. Divide by $U(1)$ to meet the boundary condition. The same radial construction works for sine.
- [Green's first identity](../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): apply Green's identity on each layer (the core field is smooth in Cartesian coordinates). In integration against a smooth test the interface boundary terms cancel because the normal fluxes match with opposite outward normals. The field belongs to $H^1$: the piecewise classical gradient is square integrable and continuity cancels interface terms in its distributional first derivatives. Only the exterior conormal derivative remains. Thus the normalized radial flux at radius one is precisely $\lambda_n/n$ when, before or after voltage normalization, one defines

$$Y=\frac{r k U'}{n U},\qquad \tau=s^n=r^{2n}.$$

The matching conditions make $Y$ continuous at positive interfaces. It equals the core conductivity at the origin by a constant extension in the core.
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): approximate arbitrary $H^1$ tests on the disk by functions smooth on the closure to pass the layerwise weak identity to all tests.
- [Sobolev trace theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): the boundary integrals in this passage converge by continuity of the disk trace into $L^2$ of its boundary. The outer normal derivative computed in the top layer is therefore the density representing the weak boundary current. No smoothness across a material interface has been assumed.
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](../../partial-differential-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/dtn-map-symmetry-and-monotonicity.md): pointwise comparison to the two constant conductivities on any concentric subdisk gives $l\le Y\le h$: rescale that disk to unit radius, where $nY$ is its angular flux coefficient and the homogeneous coefficients are $nl,nh$. This comparison alone does not order fixed-fraction designs. For that, the radial equation gives $2\tau\,dY/d\tau=(k^2-Y^2)/k$ in each constant layer. Set

$$R_h=(h-Y)/(h+Y),\qquad R_l=(Y-l)/(Y+l).$$

Both contrasts are nonnegative and no larger than $d$. Direct differentiation gives the two identities

$$\begin{aligned}
(\tau R_h)'&=\mathbf1_{\{k=l\}}\left[d+\frac{h(h-l)}{l(h+l)}\left(\frac{Y-l}{h+Y}\right)^2\right],\\
(\tau R_l)'&=\mathbf1_{\{k=h\}}\left[d+\frac{l(h-l)}{h(h+l)}\left(\frac{h-Y}{l+Y}\right)^2\right],
\end{aligned}$$

where the primes here denote $\tau$ derivatives. For example on the low material the first derivative is $(h-l)(h+Y^2/l)/(h+Y)^2$, and subtracting $d$ gives the indicated square. Interchanging the roles in the second derivative gives $(h-l)(l+Y^2/h)/(l+Y)^2$ on the high material. There are no jump terms. Each product vanishes at zero, so the integrals of these nonnegative expressions give its value at every radius.

For the upper bound take $E=\{s:k=l\}$, $a=1-f$, $R=R_h$; for the lower bound take $E=F$, $a=f$, $R=R_l$. In either case the candidate optimal arrangement is $E=[0,a]$. At $\tau=1$ the relevant contrast exceeds $d a^n$ by precisely

$$d\left(\int_E n s^{n-1}ds-a^n\right)+\int_E C\,Z(s)^2\,n s^{n-1}ds,$$

where $C>0$ and $Z$ are the appropriate prefactor and ratio from the two derivative formulas. Both terms are nonnegative: any set of length $a$ minimizes the increasing-weight integral when moved to the left end. More explicitly, with $\varepsilon=|E\setminus[0,a]|=|[0,a]\setminus E|$, the integral excess is at least $(a+\varepsilon)^n+(a-\varepsilon)^n-2a^n$. Indeed among the added points on the right the weight is smallest on $[a,a+\varepsilon]$; among the removed points on the left the weight is largest on $[a-\varepsilon,a]$, by integrating the pairwise ordering of weights on the exchanged sets. For $n\ge2$ the binomial expansion bounds this excess below by $n(n-1)a^{n-2}\varepsilon^2$. In the core arrangement $Y=k$ whenever $s\in E$, so both terms are zero. Inverting the contrast gives $Y=h(1-R_h)/(1+R_h)$ or $Y=l(1+R_l)/(1-R_l)$, proving the two values. On $[0,d]$ both inverse derivatives have absolute values bounded above and below by positive constants. Multiplication by $n$ transfers the quantitative estimate to the eigenvalue.

For $n=1$ the weight is constant and the first excess is identically zero. Apply the **other** contrast identity up to any $s\ge a$: that contrast is at least $d|[0,s]\setminus E|/s\ge d\varepsilon$, since there are already $\varepsilon$ units of wrong material in $[0,a]$ and $s\le1$. In the upper-bound calculation $Z=(Y-l)/(h+Y)=R_l(l+Y)/(h+Y)\ge(l/h)R_l$; in the lower-bound calculation $Z=(h-Y)/(l+Y)=R_h(h+Y)/(l+Y)\ge R_h$. Integrating $CZ^2$ over $E\setminus[0,a]$ of length $\varepsilon$ gives a positive constant times $\varepsilon^3$. For either choice of $E$, $\varepsilon$ is exactly the corresponding mismatch $\varepsilon_\pm$. This also proves strictness in every mode for every nonoptimal arrangement, including for $n=1$.

Finally fix either $a$ and replace $E=[0,a]$ by $[0,a-\varepsilon]\cup[a,a+\varepsilon]$, with $0<\varepsilon<\min(a,1-a)/2$. The mismatch is exactly $\varepsilon$. The weight excess equals the binomial expression above, zero for $n=1$ and $O(\varepsilon^2)$ for fixed $n\ge2$. On the unchanged inner core $Z=0$. On the two exchanged strips the $s$-equation $dY/ds=n(k^2-Y^2)/(2sk)$ bounds $|dY/ds|$ by a constant depending only on $l,h,n,a$, since $s\ge a/2$. Integrating across both strips from the unchanged core value shows that $Y$ differs from the material value of $E$ by at most $O(\varepsilon)$ there. Thus the square integral over the remaining part of $E$ is $O(\varepsilon^3)$. Combining these upper estimates with the positive lower bounds gives matching orders at both extrema, using only four layers.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.8)–(6.4.10), printed p. 227, and the opening annulus remark on printed p. 228, for the two radial harmonic powers at positive angular frequency, the regular choice on the disk and the retention of both powers on an annulus. The flux comparison identities, simultaneous optimization, equality cases, quantitative deficits and sharpness by neighboring shell exchanges are deductions here.
