# Ellipsoids and diffusion tensors from late retained heat

Let $B_d$ be the Euclidean unit ball in unknown dimension $d\ge1$. Set $E=c+Q^{1/2}B_d$ with unknown real symmetric positive definite shape matrix $Q$. On all of $\mathbb R^d$ let $u_t=\operatorname{div}(D\nabla u)$ with initial temperature $\mathbf1_E$, where the unknown diffusion tensor $D$ is constant, real symmetric and positive definite. Take the whole-space heat-semigroup solution: for $t>0$, $u(t,x)=\mathbb E[\mathbf1_E(x+\sqrt{2t}\,D^{1/2}G)]$ with $G$ a standard real Gaussian vector. Observe the unnormalized retained heat $H(t)=\int_E u(t,x)\,dx$ at labeled times. There is no absorbing boundary.

Exact observations at any sequence $t_j\to\infty$ determine $d$, the volume $V$ of $E$, $\det D$, and the eigenvalues, with multiplicity, of $S=D^{-1/2}QD^{-1/2}$. The square roots of these eigenvalues are the semiaxes measured in diffusion coordinates. Once the leading power and amplitude have been found, the next **$d$** late-time coefficients suffice. If $V$ is independently supplied, the next **$d-1$** suffice. Both counts are sharp in general; with known $V$ the count at $d=1$ is already zero. An early-time limit, if available, supplies $V$ but is not needed for the first assertion.

Two models produce identical records if and only if, in the same dimension, their ellipsoids and diffusion tensors are related by translation and a simultaneous linear change of coordinates of absolute determinant one. In particular, isotropic diffusion leaves only the rigid position of the ellipsoid undetermined, whereas a known ball determines the eigenvalues of the diffusion tensor but not its orientation.

## Depends on

- [Volume of an ellipsoid](../../../convex-analysis-and-variations/ellipsoid-method/volume-ellipsoid.md): write $\omega_d=|B_d|$. The volume $V=\omega_d\sqrt{\det Q}$ is tied to both the diffusivity and the axes in diffusion coordinates: $V^2=\omega_d^2\det D\det S$. This constraint saves a coefficient when the volume is supplied.

## Proof depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): put $x=D^{1/2}z$ to transform the generator to the ordinary Laplacian. In physical coordinates the kernel is $(4\pi t)^{-d/2}(\det D)^{-1/2}\exp[-x^TD^{-1}x/(4t)]$. Its convolution with the indicator, integrated over that ellipsoid, gives

$$ H(t)=L t^{-d/2}\,\mathbb E e^{-X/(4t)},\qquad L=\frac{V^2}{(4\pi)^{d/2}\sqrt{\det D}},\qquad X=(U-U')^TQ^{1/2}D^{-1}Q^{1/2}(U-U'),$$

where $U,U'$ are independent uniform ball points. The middle matrix in $X$ has the same eigenvalues as $S$: these are $M^TM$ and $MM^T$ for $M=D^{-1/2}Q^{1/2}$. The distribution of $U-U'$ is rotation invariant and of bounded support, so $X$ depends in law only on these eigenvalues. Also, as $t\downarrow0$, for each interior $x$, the shifted Gaussian point in the semigroup formula tends almost surely to $x$ as $t\downarrow0$, so its probability of lying in $E$ tends to one and stays between zero and one. The ellipsoid's boundary is null and dominated convergence gives $H(0+)=V$.

At infinity, boundedness of $X$ gives a convergent power series $t^{d/2}H(t)/L=\sum_{k\ge0}(-1)^k\mathbb E[X^k]/(4^k k! t^k)$. Thus $d=-2\lim\log H(t)/\log t$ and $L=\lim t^{d/2}H(t)>0$. Subtracting the known lower terms and multiplying by the next power of $t$ obtains the moments successively even if the sample times are sparse.

**The radial factor.** Write $U-U'=\rho\Theta$. Its direction $\Theta$ is uniform on the real unit sphere and independent of $\rho$ by rotational invariance (in dimension one this means a uniform sign). The zero displacement has probability zero. More explicitly the density of the displacement is proportional to the overlap of two unit balls separated by $\rho$. Cutting their lens at its midplane gives overlap $2\omega_{d-1}\int_{\rho/2}^1(1-v^2)^{(d-1)/2}dv$ for $0\le\rho\le2$, including the interval case with $\omega_0=1$. In polar coordinates multiply by $\rho^{d-1}$ and normalize. With $(a)_k=a(a+1)\cdots(a+k-1)$ and $(a)_0=1$, this yields

$$ b_{d,k}:=\mathbb E\rho^{2k}=4^k\frac{d}{d+2k}\frac{((d+1)/2)_k}{(d+1)_k}.$$

Indeed, interchange the $\rho,v$ integrals for the $2k$th moment: the inner integral is $(2v)^{d+2k}/(d+2k)$. Divide by the expression at $k=0$ and substitute $u=v^2$ in the remaining integrals; the ratio of beta integrals is $((d+1)/2)_k/(d+1)_k$ (also by successive integration by parts). Thus the recovered moments divided by $b_{d,k}$ are the moments $m_k$ of $\Theta^T S\Theta$.

**Axis polynomial.** If $s_1,\ldots,s_d$ are the eigenvalues of $S$, then near $z=0$,

$$ A(z):=\sum_{k\ge0}\frac{(d/2)_k}{k!}m_k z^k=\prod_{i=1}^d(1-s_i z)^{-1/2}.$$

For a standard real Gaussian $G$, integrate $\exp(zG^TSG/2)$ along eigenvectors to obtain the product for small real $z$. In polar coordinates $G/|G|$ has the preceding uniform angular law, independent of the radius; the radial integrals give $\mathbb E|G|^{2k}=2^k(d/2)_k$ by substitution $u=|G|^2/2$. Taylor expansion now proves the identity. This factor of one half comes from a real sphere.

Knowing $m_1,\ldots,m_d$ determines $A^{-2}$ up to degree $d$ by ordinary series arithmetic (its constant term is one). This is the entire polynomial $\prod_i(1-s_i z)$. Its roots give the reciprocals of the squared generalized semiaxes, counted with multiplicity. Put $P=\prod_i s_i$. The two amplitude/volume identities then give

$$ \sqrt{\det D}=\frac{(4\pi)^{d/2}L}{\omega_d^2 P},\qquad V=\omega_d\sqrt{P}\sqrt{\det D}.$$

If instead $V$ is known, $\sqrt{\det D}=V^2/((4\pi)^{d/2}L)$ is known first, and so is $P=V^2/(\omega_d^2\det D)$. The coefficients of $A^{-2}$ through degree $d-1$, together with its known degree-$d$ coefficient $(-1)^dP$, now suffice.

**Sharpness.** Start with distinct positive $s_i$ and their monic characteristic polynomial $p(x)=\prod_i(x-s_i)$. For the late-only case perturb the constant coefficient of $p$ slightly. The roots remain positive and simple: the signs at the endpoints of disjoint small brackets around the original roots persist. The first $d-1$ elementary symmetric coefficients stay fixed, so $A$ through degree $d-1$ and the corresponding pair-distance moments are unchanged, but $P$ changes. In each model choose an isotropic tensor $D=\kappa I$ with $\kappa^{d/2}=(4\pi)^{d/2}L/(\omega_d^2 P)$ and take $Q=\kappa\operatorname{diag}(s_i)$. Both models have the prescribed common $L$ and identical next $d-1$ coefficients, yet their generalized semiaxes differ. This also works for $d=1$. For fixed known volume and $d\ge2$, perturb the coefficient of $x$ instead, leaving $P$ and the first $d-2$ elementary symmetric coefficients fixed. The same bracket argument and identical choice of $\kappa$ give equal volume, $L$ and first $d-2$ corrections, but different axis polynomials. Thus a shorter initial segment of the late-time expansion cannot suffice uniformly, either with unknown volume or (for $d\ge2$) with known volume.

**Complete ambiguity and data test.** Under $x\mapsto Tx+b$ both $Q$ and $D$ transform by congruence $M\mapsto TMT^T$. When $|\det T|=1$, volume, $\det D$ and the generalized eigenvalues are unchanged and the probabilistic formula gives the same entire record. Conversely two recovered pairs with these invariants have $S_2=O S_1 O^T$ for an orthogonal $O$. Then $T=D_2^{1/2}OD_1^{-1/2}$ has absolute determinant one and carries both matrices to their counterparts. Translate the centers to match. For an arbitrary proposed record, require positive readings, existence of the specified limits with positive integer dimension and positive leading amplitude, and an axis polynomial of exact degree $d$ with positive real reciprocal roots (multiplicities allowed). Use the formulas above, or the known volume constraint, and build the isotropic representative just used. Check its exact heat integral against every supplied reading and its volume against any supplied volume. These tests are necessary and the constructed representative proves sufficiency: finitely many matched coefficients alone do not validate arbitrary readings.

Under an isotropic model assumption $D=\kappa I$, $\kappa=(\det D)^{1/d}$, and the physical semiaxes are $\sqrt{\kappa s_i}$. For a ball of known radius $r$, $Q=r^2 I$ and the tensor eigenvalues are $r^2/s_i$; changing their orthogonal eigenbasis does not change the observations.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.18)–(3.2.24), printed pp. 111–112, for isotropic whole-space heat convolution and the Gaussian kernel. The tensor change of coordinates, pair-distance factors, recovery, ambiguity classification and sharp coefficient counts are deductions here.
