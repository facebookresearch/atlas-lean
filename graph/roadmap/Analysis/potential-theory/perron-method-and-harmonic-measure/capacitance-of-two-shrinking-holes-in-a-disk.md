# Inverse capacitance of two shrinking holes in a grounded disk

Fix $a\in\mathbb C$, $|a|<1$, a unit complex number $e$, $d>0$, and $0<\alpha<\min(\beta_1,\beta_2)$. For small $\epsilon>0$ remove the two closed disks with centers $a_1=a+(d/2)\epsilon^\alpha e$, $a_2=a-(d/2)\epsilon^\alpha e$ and radii $r_i=\epsilon^{\beta_i}$ from the open unit disk. Call the remaining domain $\Omega$, the hole boundaries $\Gamma_i$, and the outer circle $\Gamma_0$. Let $h_j$ be harmonic on $\Omega$, equal to $1$ on $\Gamma_j$ and $0$ on the other two circles. Use the normal **outward from $\Omega$**, pointing into each hole. Define the capacitance matrix $C$ by

$$
 C_{ij}=\int_{\Gamma_i}\partial_\nu h_j\,ds,\qquad 1\le i,j\le2.
$$

Thus $Cv$ is the pair of outward hole fluxes for inner boundary values $v=(v_1,v_2)^{\mathsf T}$ and outer value zero. Write $t=\log(1/\epsilon)$, $\mathbf1=(1,1)^{\mathsf T}$, $H=\left(\begin{smallmatrix}\beta_1&\alpha\\\alpha&\beta_2\end{smallmatrix}\right)$, and $J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. Then $C$ is symmetric positive definite and

$$
 2\pi C^{-1}=tH+\log(1-|a|^2)\,\mathbf1\mathbf1^{\mathsf T}-(\log d)J+O(\epsilon^\gamma),\qquad \gamma=\min\{\alpha,\beta_1-\alpha,\beta_2-\alpha\}.
$$

The error is in Euclidean operator norm. Its constant and the smallness threshold may depend on $1-|a|$, $d$, $\alpha$, $\beta_1$, $\beta_2$, not on $e$. In particular the common and opposite unit voltages give respectively

$$
 C\binom{1}{1}=\frac{2\pi}{t(\beta_1\beta_2-\alpha^2)}\binom{\beta_2-\alpha}{\beta_1-\alpha}+O(t^{-2}),\qquad
 C\binom{1}{-1}=\frac{2\pi}{t(\beta_1\beta_2-\alpha^2)}\binom{\beta_2+\alpha}{-\beta_1-\alpha}+O(t^{-2}).
$$

These are charge vectors, not a claim that common and opposite voltages are eigenvectors when the radii differ.

## Depends on

- [Harmonic measure](is-harmonic-measure.md): $h_j(z)$ is the harmonic measure, at $z$, of the entire $j$th inner boundary component. Its boundary datum is continuous on the three disjoint circles. We work with these harmonic functions, not point masses on their boundaries.
- [Dirichlet Green's function from a harmonic correction](../green-s-identities-and-green-s-functions/dirichlet-green-function.md): for a center $w$ use the disk function $G_w(z)=\log|1-\bar w z|-\log|z-w|$. This is $2\pi$ times the Dirichlet Green function for $-\Delta$ in the full disk, not in the perforated domain. Indeed the first term is harmonic (locally the real part of a holomorphic logarithm), the second has the indicated point singularity, and on the unit circle the moduli in the difference agree. Off the center the Laplacian of $\log|z-w|$ is zero by the radial formula $f^{\prime\prime}+f^\prime/r$.

## Proof depends on

- [Boundary values of the Perron envelope at barrier points](boundary-values-of-the-perron-envelope.md): each boundary point admits an exterior tangent disk touching the closure of $\Omega$ only there: take a smaller internally tangent disk inside a hole, or an externally tangent disk outside the unit circle. If its center and radius are $c,R$, then $\log(R/|z-c|)$ is a continuous harmonic barrier, zero at the contact point and negative elsewhere on the boundary. Perron solvability gives the harmonic functions $h_j$, continuous through their boundary values.
- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): these solutions extend harmonically across each boundary arc after subtracting its prescribed constant and reflecting. In a local branch of $\log(z-c)$ centered on the relevant circle’s center $c$, the arc becomes a straight line; the Laplacian transforms by a positive factor under this conformal coordinate. In a small coordinate disk crossing that line, take the solution’s values on its interior semicircle and extend them oddly to the other semicircle. The two endpoint values are zero so the resulting circle data are continuous. Their disk Poisson extension is odd by uniqueness, vanishes on the diameter, and agrees with the original on the interior half disk by boundary uniqueness. This proves smoothness up to each circle, so the normal derivatives and the integrations by parts below are classical.
- [Green's first identity](../green-s-identities-and-green-s-functions/first-green-identity.md): Green’s identity gives $C_{ij}=\int_\Omega\nabla h_i\cdot\nabla h_j$. Hence the matrix is symmetric, and its quadratic form is the Dirichlet energy of the voltage extension. Zero energy would make that extension constant on the connected domain, hence zero by the grounded circle and zero on both holes; this proves strict positivity. Moreover $h_i$ minimizes energy at its boundary data: the cross term in the energy of $h_i+w$ vanishes by integration by parts when $w$ has zero trace. For continuous piecewise smooth competitors this follows on the separate pieces, with the flux of the smooth $h_i$ cancelling across internal boundaries.

Write $D=d\epsilon^\alpha$ for the center spacing. Take $\epsilon$ small enough that $r_i<D/4$, the two disks of radius $D/3$ about the centers lie inside the unit disk, and $\log((D/3)/r_i)\ge (\beta_i-\alpha)t/2$. For a competitor use $\log((D/3)/|z-a_i|)/\log((D/3)/r_i)$ between $r_i$ and $D/3$, and zero outside that annulus. Its Dirichlet energy by polar integration is $2\pi/\log((D/3)/r_i)$. Consequently $C_{ii}\le 4\pi/[(\beta_i-\alpha)t]$.
- [Weak maximum principle for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md): the maximum and minimum principles give $0\le h_i\le1$. Taking one-sided normal derivatives from the domain shows $\partial_\nu h_i\ge0$ on $\Gamma_i$ and $\partial_\nu h_i\le0$ on the other two circles. Its flux over the entire boundary is zero by harmonicity. Hence $\int_{\partial\Omega}|\partial_\nu h_i|\,ds=2 C_{ii}\le 8\pi/[(\beta_i-\alpha)t]$. This total-variation estimate is needed: a small boundary-value error alone does not give a pointwise bound on its derivative.
- [Green's second identity](../green-s-identities-and-green-s-functions/second-green-identity.md): let $K_{ii}=\log((1-|a_i|^2)/r_i)$ and $K_{ij}=G_{a_j}(a_i)$ for $i\ne j$. This matrix is symmetric because $|1-\bar a_j a_i|=|1-\bar a_i a_j|$. On $\Gamma_i$ the function $G_{a_j}$ differs from $K_{ij}$ by at most $C_0\max_l r_l/D$, uniformly in $i,j$. Indeed take $D$ and both radii less than $(1-|a|)/4$; all points used in these estimates are then bounded away from the outer circle by $(1-|a|)/2$. The logarithm $\log|1-\bar a_j z|$ has gradient bounded there by $2/(1-|a|)$, uniformly in the direction of separation. For $i=j$ the singular logarithm is exactly $\log r_i$ on $\Gamma_i$; for $i\ne j$ its change is bounded by $r_i/(D-r_i)$ using the segment from $a_i$ to the boundary point. We may take $D\le1$ in absorbing the regular error into $C_0\max_l r_l/D$.

The integral of $\partial_\nu G_{a_j}$ on $\Gamma_i$ is $2\pi\delta_{ij}$: harmonic terms extending across the enclosed disk have zero flux there, while $-\log|z-a_i|$ differentiated toward its center contributes $1/r_i$ around its own circle. Both $G_{a_j}$ and $h_i$ are harmonic on $\Omega$ so Green reciprocity gives

$$
 2\pi\delta_{ij}=\int_{\partial\Omega}h_i\partial_\nu G_{a_j}\,ds
 =\int_{\partial\Omega}G_{a_j}\partial_\nu h_i\,ds=(CK)_{ij}+E_{ij}.
$$

The outer boundary contributes zero on the second integral. The rowwise total-variation bound gives $\|E\|\le C_1\max_l r_l/(Dt)$, with $C_1$ depending only on $1-|a|$ and $\min_l(\beta_l-\alpha)$; passing from entry bounds to operator norm costs at most a factor two. Now $CK=2\pi I-E$. For large $t$, $\|E\|<\pi$, so $\|C^{-1}\|=\|K(2\pi I-E)^{-1}\|\le\|K\|/\pi$. Directly from its entries $\|K\|\le C_2 t$ for $t\ge1$, with $C_2$ depending only on the listed parameters. Thus $\|2\pi C^{-1}-K\|=\|C^{-1}E\|\le C_1C_2\max_l r_l/(\pi D)$. This inversion does not assume a lower capacitance bound.

Finally each regular logarithm in $K$ equals $\log(1-|a|^2)+O(D)$, since both arguments are within $D/2$ of $a$ and the denominator of the logarithmic derivative is bounded away from zero as above. The diagonal singular logarithms contribute $\beta_i t$ exactly and the off-diagonal ones contribute $\alpha t-\log d$. Combining $D=d\epsilon^\alpha$ and $\max_l r_l/D=d^{-1}\epsilon^{\min_l\beta_l-\alpha}$ proves the stated power bound. The threshold need only enforce the preceding separation, outer margin, annulus logarithm and small-error inequalities; all depend only on the listed parameters. Since $H$ is positive definite ($\beta_i>\alpha>0$), factoring $tH$ and inverting the bounded correction gives $C=(2\pi/t)H^{-1}+O(t^{-2})$. Applying this to the two voltage vectors yields the displayed charges.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=261), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2.1, (7.2.3)–(7.2.4), printed p. 251, for Green’s identities (converted from the book’s inward normal to the outward normal here); the planar case of (7.2.8), printed p. 253, for the logarithmic normalization; §7.2.5, Theorem 7.2.5(i), printed p. 257, for harmonic maximum and minimum comparison. Proving harmonicity away from the pole is posed as an exercise in Exercise 7.2.1, printed p. 253. The two-hole inverse capacitance, total-variation and error estimates, and the leading charges are deductions here.
