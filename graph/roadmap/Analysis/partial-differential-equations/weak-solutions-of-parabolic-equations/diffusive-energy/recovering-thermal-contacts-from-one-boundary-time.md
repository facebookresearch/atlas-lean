# Recovering thermal contacts from one boundary observation time

Consider $N\ge2$ labeled semi-infinite rods. On rod $i$, $x\ge0$ increases away from its contact end, and $c_i u_{i,t}=k_i u_{i,xx}$ with constant $c_i,k_i>0$. The endpoints have no storage. They exchange heat through finite symmetric conductances $g_{ij}=g_{ji}\ge0$ ($g_{ii}=0$) whose positive edges form a connected graph. Writing $b_i(t)=u_i(0,t)$ and $(L b)_i=\sum_j g_{ij}(b_i-b_j)$, the boundary condition is

$$
 k_i u_{i,x}(0+,t)=(L b(t))_i,\qquad t>0.
$$

The endpoint temperatures need **not** agree: the right side is the heat current exported by rod $i$ to the other ends. For initial temperatures $u_i(x,0)=\theta_i$ constant along each rod, take the solution continuous up to initial time and the endpoints, classical in the open rods at positive times, with the indicated right derivatives, and bounded on every finite time strip. It exists and is unique.

At a known $\tau>0$, suppose the **full** response matrix $R$ is observed: $b(\tau)=R\theta$ for every input $\theta\in\mathbb R^N$ (equivalently, for $N$ linearly independent inputs). Let $e_i=\sqrt{k_ic_i}$, $E=\operatorname{diag}(e_i)$, and $B=E^{-1/2}LE^{-1/2}$. Then

$$
 R=E^{-1/2}\Phi_\tau(B)E^{1/2},\qquad \Phi_\tau(s)=e^{\tau s^2}\operatorname{erfc}(s\sqrt\tau),\quad s\ge0.
$$

A real $N\times N$ matrix is such a response exactly when it passes the following tests in order:

1. All entries of $R$ are strictly positive and its rows sum to one. Put $d_i=(R_{1i}/R_{i1})/\sum_j(R_{1j}/R_{j1})$ and $D=\operatorname{diag}(d_i)$.
2. $Y=D^{1/2}RD^{-1/2}$ is symmetric and all its eigenvalues lie in $(0,1]$.
3. Every off-diagonal entry of $C=D^{1/2}\Phi_\tau^{-1}(Y)D^{1/2}$ is nonpositive. Here $\Phi_\tau^{-1}$ is the inverse *scalar function* on $(0,1]$, applied to the eigenvalues, not a matrix reciprocal.

If admissible, the data determine exactly $(E,L)=(\sigma D,\sigma C)$ for arbitrary $\sigma>0$, hence also the labeled graph of nonzero conductances. They do not determine the common scale, any individual diffusivity, or the separate capacities and conductivities.

## Depends on

- [Fundamental solution of the heat equation](../../heat-equation/heat-kernel.md): the unit-diffusivity heat kernel on the line is $(4\pi t)^{-1/2}e^{-y^2/(4t)}$. On $y\ge0$ write $J_t(y)=(\pi t)^{-1/2}e^{-y^2/(4t)}$ for twice that Gaussian. It has integral one on the half-line.
- [Kernel of the weighted Laplacian of an arc network connected from a root](../../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/weighted-laplacian-mul-vec-eq-zero-iff-o.md): each contact may be given an arbitrary orientation to form the weighted Laplacian. Directly, $v^{\mathsf T}Lv=\sum_{i<j}g_{ij}(v_i-v_j)^2$. It is nonnegative, and by connectedness its only zero vectors in the sense of this quadratic form are the constant vectors. The exchange law conserves total contact current since the rows and columns of $L$ sum to zero.

## Proof depends on

- [Spectral theorem for compact normal operators](../../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md): set $a_i=k_i/c_i$ and $v_i(y,t)=\sqrt{e_i}\,u_i(\sqrt{a_i}\,y,t)$. Then $v_t=v_{yy}$ on the common half-line and $v_y(0,t)=Bv(0,t)$ since $k_i/\sqrt{a_i}=e_i$. Initially $v=E^{1/2}\theta$. The real symmetric $B$ has an orthonormal eigenbasis with real nonnegative eigenvalues (equivalently diagonalize its complexification and use a real basis in each conjugation-invariant eigenspace). Each mode solves a scalar heat equation with $v_y(0)=s v(0)$ for its eigenvalue $s\ge0$, and with constant initial value.
- [Tail integral form of the complementary error function](../../heat-equation/fick-diffusion/erfc-tail.md): for unit initial value the modal solution is

$$
 H_s(y,t)=\int_0^y J_t(z)\,dz+\int_0^\infty e^{-sr}J_t(y+r)\,dr.
$$

Both terms solve the heat equation at positive times: for the first integrate $\partial_t J_t=\partial_z^2 J_t$ and use $J_t'(0)=0$, and for the second differentiate the Gaussian under the integral (its derivatives are dominated by integrable polynomial times Gaussian bounds on compact positive-time intervals). Differentiating in $y$ and integrating by parts in $r$ cancels $J_t(y)$ and gives $\partial_y H_s=s\int_0^\infty e^{-sr}J_t(y+r)dr$. At zero this is $s H_s(0,t)$ as required. Completing the square shows $H_s(0,t)=\int_0^\infty e^{-sr}J_t(r)dr=e^{s^2t}\operatorname{erfc}(s\sqrt t)$. For $s=0$ one has $H_0=1$ identically. In general $0\le 1-H_s(y,t)=\int_0^\infty (1-e^{-sr})J_t(y+r)dr\le1-\Phi_t(s)\to0$ uniformly in $y$ as $t\downarrow0$, by scaling $r=\sqrt t\,z$ in the Gaussian integral. Thus the formula really attains its initial data, even at the end. Multiply each scalar solution by its modal initial value and undo the orthogonal and spatial changes. This constructs a strip-bounded solution with the asserted boundary matrix.
- [Weak maximum principle for second-order uniformly parabolic operators](../parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md): for uniqueness consider a scalar difference $w$ with zero initial data, $w_t=w_{yy}$ and $w_y(0)=s w(0)$. Fix a finite strip $0\le t\le T$. Subtract the barrier $h=\eta e^{3t}(1+(y-1)^2)$, $\eta>0$. The difference is strictly negative initially and at a sufficiently distant right boundary for the whole strip because $w$ is bounded. Also $h_t-h_{yy}>0$. A positive maximum at positive time cannot occur in the spatial interior: the time derivative there is nonnegative at a strip maximum (one-sided at $T$) and the second space derivative is nonpositive. At $y=0$ the right derivative of $w-h$ is $s(w-h)+sh-h_y>0$ at a positive maximum, which is impossible there. Thus $w\le h$. Repeat with $-w$ and let $\eta\downarrow0$, choosing the distant boundary beyond the point being tested each time. This includes the zero eigenvalue and proves bounded uniqueness for all modes, hence for the coupled rods.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the Gaussian integral for $\Phi_\tau$ is continuous in $s\ge0$, starts at one, is strictly decreasing because the integrand strictly decreases for every $r>0$, and tends to zero by dominated convergence. It therefore has the stated single-valued inverse. In particular $E^{1/2}R E^{-1/2}$ is symmetric with eigenvalues in $(0,1]$.
- [Exponential of a complex square matrix](../../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md): put $Q=E^{-1}L$. By diagonalizing $B$ in the Gaussian integral, $R=\int_0^\infty J_\tau(r)e^{-rQ}dr$. For every $r>0$ the integrand’s matrix exponential has strictly positive entries. Indeed choose $c\ge\max_i Q_{ii}$, so $A=cI-Q$ has nonnegative entries. In $e^{-rQ}=e^{-rc}\sum_{k\ge0}r^kA^k/k!$ a positive path of length $k$ contributes positively to the entry between its endpoints; the identity supplies the diagonal. Connectivity gives such paths for all distinct pairs. Since $Q\mathbf1=0$, $e^{-rQ}\mathbf1=\mathbf1$ and hence $R\mathbf1=\mathbf1$. This is why even rods without a direct contact have a positive measured response to each other.

The symmetry of $E^{1/2}RE^{-1/2}$ says $e_iR_{ij}=e_jR_{ji}$. Since all entries are positive the first row and column determine $e_i/e_1$, so $D=E/\sum_i e_i$ and $(d_i)$ is also a stationary row distribution. It is unique: a real vector fixed on the right by a strictly positive row-stochastic matrix is constant by testing its largest coordinate. The left eigenspace at one then has the same dimension one. Applying the scalar inverse on the symmetric conjugate recovers $B$, and consequently $C=L/\sum_i e_i$. All three tests are necessary.
- [The complementary error function at zero](../../heat-equation/fick-diffusion/erfc-zero.md): conversely suppose the tests hold. Since $R\mathbf1=\mathbf1$, $D^{1/2}\mathbf1$ is fixed by $Y$. The identity $\operatorname{erfc}(0)=1$ gives $\Phi_\tau^{-1}(1)=0$, hence $C\mathbf1=0$. Symmetry, zero row sums and the off-diagonal sign make $C$ the conductance Laplacian with edges of weights $-C_{ij}$ for $i\ne j$. The graph must be connected: otherwise $C$, its conjugate by $D^{-1/2}$ on both sides, and every spectral function of that symmetric block-diagonal matrix would preserve the same disconnected blocks, but $R$ has no zero entries. Take any $\sigma>0$, set $E=\sigma D$ and $L=\sigma C$. The forward formula gives exactly $R$ by scalar functional inversion. All such scales produce the same response. Finally each rod diffusivity $a_i>0$ can be freely prescribed: $k_i=e_i\sqrt{a_i}$ and $c_i=e_i/\sqrt{a_i}$ have the required product. Thus even observing the full boundary map at this time does not separate $k_i$ and $c_i$.

For example the sign test is not implied by a positive reversible matrix with positive spectrum. At $\tau=1$ take three labels, $P=\mathbf1\mathbf1^{\mathsf T}/3$, $u=(1,-1,0)^{\mathsf T}/\sqrt2$ and $v=(1,1,-2)^{\mathsf T}/\sqrt6$. The symmetric stochastic matrix $P+\Phi_1(1)uu^{\mathsf T}+\Phi_1(4)vv^{\mathsf T}$ has positive eigenvalues and strictly positive entries: $\Phi_1(1)<1/\sqrt\pi<2/3$ by its integral, and $0<\Phi_1(4)<1$. Yet $D=I/3$, and $C=(uu^{\mathsf T}+4vv^{\mathsf T})/3$ has $C_{12}=1/18>0$. It cannot come from nonnegative thermal contacts.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4, Example 1.4.5, (1.4.10)–(1.4.12), printed pp. 18–19, for the heat flux law and the heat equation with constant capacity and conductivity; §3.2.1, (3.2.3), printed p. 106, for the line Gaussian kernel. The imperfect-contact model’s modal solution, response and bounded uniqueness, the one-time admissibility test and the identification up to scale are deductions here.
