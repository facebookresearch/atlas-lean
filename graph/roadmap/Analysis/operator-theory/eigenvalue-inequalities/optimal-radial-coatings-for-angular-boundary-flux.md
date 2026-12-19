# Optimal radial coatings for angular boundary flux

Fill the unit disk with two isotropic materials of conductivities $0<l<h$, in finitely many concentric layers. The number of layers is unrestricted and no minimum thickness is assumed. Prescribe the ordinary area fraction $0<f<1$ occupied by $h$. For an integer $n\ge1$, write $\lambda_n$ for the outward boundary current coefficient when the prescribed voltage is $\cos(n\theta)$: the current is $\lambda_n\cos(n\theta)$. The sine mode has the same eigenvalue. Here $n$ labels angular frequency, not a position in an eigenvalue list with multiplicities.

Put $d=(h-l)/(h+l)$. Then every design satisfies

$$ n l\frac{1+d f^n}{1-d f^n}=:\lambda_n^-\ \le\ \lambda_n\ \le\ \lambda_n^+:=n h\frac{1-d(1-f)^n}{1+d(1-f)^n}.$$

A high-conductivity **core** of radius $\sqrt f$ minimizes all the modes simultaneously. A high-conductivity **outer shell** beginning at radius $\sqrt{1-f}$ maximizes them simultaneously. Even equality for one positive mode forces the corresponding design up to area zero.

**Quantitative distinction between the dipole and higher modes.** Use $s=r^2\in[0,1]$, so interval length in $s$ equals area divided by $\pi$. Write $F$ for the high material, $F_-=[0,f]$, $F_+=[1-f,1]$, and $\varepsilon_\pm=|F\mathbin{\triangle}F_\pm|/2$. For fixed $l,h,f,n$ there are strictly positive constants independent of the number of layers such that

$$\lambda_n^+-\lambda_n\ \ge c_+\varepsilon_+^{\,q_n},\qquad \lambda_n-\lambda_n^-\ \ge c_-\varepsilon_-^{\,q_n},\qquad q_1=3,\quad q_n=2\ (n\ge2).$$

Neither exponent can be lowered. At either optimal interface, interchanging two neighboring shells of equal small area gives a deficit of order exactly $\varepsilon^{q_n}$, with the other parameters fixed.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](../../partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/dirichlet-to-neumann-map.md): the outward boundary current $k\partial_\nu u$ for conductivity $k$, defined weakly.

## Proof depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](../../partial-differential-equations/elliptic-equations/elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/conductivity-equation-dirichlet-problem.md): uniqueness of the weak solution, which identifies it with the separated layered field.
- [Green's first identity](../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): layer by layer, to identify the weak boundary current.
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): passing from smooth to all $H^1$ test functions.
- [Sobolev trace theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): continuity of the boundary integrals in that passage.

## Expansion

A good expansion links:

- A page defining a concentric layered two-material design of the unit disk and its area fraction.
- The separated harmonic functions $r^{\pm n}\cos(n\theta)$, $r^{\pm n}\sin(n\theta)$ and the regular choice $r^n$ on the disk (Victor Ivrii, *Partial Differential Equations*, APM346 snapshot of 7 June 2021, §6.4.1, (6.4.8)–(6.4.10), printed p. 227).
- The angular boundary current of a layered radial conductivity as $n$ times the normalized radial flux, with its Riccati equation $2\tau\,dY/d\tau=(k^2-Y^2)/k$ in each layer.
- The rearrangement estimate for the integral of a nondecreasing power weight over a set of given length in $[0,1]$.
- Lipschitz functions on the disk lie in $H^1$, with weak gradient equal to the almost-everywhere gradient (Rademacher's theorem).
- Uniqueness for locally Lipschitz ordinary differential equations.

- The main result is derived here; the definitions it uses are those of the pages linked under `## Depends on`.
