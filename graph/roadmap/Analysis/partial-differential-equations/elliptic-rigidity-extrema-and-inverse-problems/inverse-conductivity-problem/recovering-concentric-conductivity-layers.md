# Recovering concentric conductivity layers from sparse angular boundary measurements

On the unit disk suppose the isotropic conductivity is $\sigma_j>0$ for $R_{j-1}<r<R_j$, where $0=R_0<R_1<\cdots<R_m=1$. The number of regions, their conductivities and all the interior radii are unknown. Merge adjacent regions of equal conductivity, so that $\sigma_j\ne\sigma_{j-1}$ for $j\ge2$. For each positive integer $n$, the Dirichlet-to-Neumann map sends $\cos(n\theta)$ to $\lambda_n\cos(n\theta)$. Exact values of $\lambda_n$ on **any unbounded set** of positive integers determine all the merged regions, up to the irrelevant values on the interface circles.

Here is the reconstruction. Write $Y_j(n)$ for $R_j/n$ times the corresponding flux eigenvalue of the subdisk $r<R_j$. Start with $R_m=1$ and $Y_m(n)=\lambda_n/n$. At the current outer radius $R_j$ compute, along the given mode set,

$$
 \sigma_j=\lim_{n\to\infty}Y_j(n),\qquad D_j(n)=\frac{\sigma_j-Y_j(n)}{\sigma_j+Y_j(n)}.
$$

If all the sampled $D_j(n)$ vanish, the remaining subdisk is homogeneous. Otherwise the next interface and conductivity contrast satisfy

$$
 q_j=\lim_{n\to\infty}|D_j(n)|^{1/(2n)}=\frac{R_{j-1}}{R_j},\qquad
 d_j=\lim_{n\to\infty}q_j^{-2n}D_j(n)=\frac{\sigma_j-\sigma_{j-1}}{\sigma_j+\sigma_{j-1}}.
$$

Thus $R_{j-1}=q_jR_j$ and $\sigma_{j-1}=\sigma_j(1-d_j)/(1+d_j)$. Remove this shell by setting $z_n=q_j^{-2n}D_j(n)$ and using $Y_{j-1}(n)=\sigma_j(1-z_n)/(1+z_n)$ on the **same** sampled modes. The stopping test uses the whole given mode set, not a single vanishing measurement.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md): the boundary voltage is the specified real cosine and the measured flux is in the outward radial direction. The eigenvalue uses flux per unit boundary length; $Y_j(n)$ scales that flux eigenvalue by $R_j/n$.

## Proof depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md): positive finitely many conductivity values give uniform ellipticity and uniqueness of the weak Dirichlet solution on every subdisk. To construct the mode, write $v(r)\cos(n\theta)$. In a constant layer the polar Laplace equation is $r^2v^{\prime\prime}+rv^\prime-n^2v=0$, with independent solutions $r^n,r^{-n}$ (set $s=\log r$). At the origin $r^{-n}$ has infinite Dirichlet energy, so the regular core normalized to value one at $R_1$ has radial amplitude $(r/R_1)^n$ and $Y_1(n)=\sigma_1$.
- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): piece together the radial amplitudes continuously. The resulting piecewise smooth potential is in $H^1$: in its distributional first derivatives the interface terms from the values cancel. Applying Green’s identity separately in each layer against a smooth test function gives two opposite normal orientations at each common circle. Their terms cancel exactly when the increasing-radius flux $\sigma v^\prime$ is continuous there. Conversely, if the mode is weakly harmonic, a test function supported near a single interface with angular part $\cos(n\theta)$ forces the flux jump there to be zero. Matching both traces therefore constructs the weak solution, and the surviving outer boundary term gives its measured current $\sigma_j v^\prime(R_j)\cos(n\theta)$ when $v(R_j)=1$; the identity extends from smooth tests by density.
- [Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map](dtn-map-symmetry-and-monotonicity.md): the boundary energy is strictly positive on a nonconstant cosine, so $Y_j(n)>0$. For the transfer, normalize the incoming mode to $v(R_{j-1})=1$. The next shell has $v(r)=A(r/R_{j-1})^n+B(R_{j-1}/r)^n$, with $A+B=1$ and $\sigma_j(A-B)=Y_{j-1}(n)$ by flux continuity. Hence $A>0$ and $|B|<A$, so the new outer value is positive and can be renormalized. Taking the ratio of the scaled flux to the value at $R_j$ gives exactly $D_j(n)=q_j^{2n}B/A=q_j^{2n}(\sigma_j-Y_{j-1}(n))/(\sigma_j+Y_{j-1}(n))$. In particular $|D_j(n)|\le q_j^{2n}<1$ in a genuine shell. Since $Y_j(n)=\sigma_j(1-D_j(n))/(1+D_j(n))$, its limit is $\sigma_j$ in every shell, as it is in the core. Now $B/A$ tends to the nonzero number $d_j$ at a merged interface, so its absolute $2n$th root tends to one and it is eventually nonzero even on a sparse unbounded mode set. This proves the two limit formulas and rules out mistaken stopping above a genuine jump. The same exact relation gives $|z_n|<1$ and the stated inverse for each sampled mode, not just asymptotically. Iteration reaches the constant core in finitely many shell removals. Inserting a fictitious interface between identical conductivities changes neither the weak equation nor its map; such an interface cannot be recovered.

## Related topics

- [Astala–Päivärinta global uniqueness for bounded planar conductivities](astala-paivarinta-bounded-planar-uniqueness.md): gives global planar uniqueness from the full map for rough conductivities, whereas the present formulas use a restricted class and only selected modal eigenvalues.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.8)–(6.4.10), printed p. 227 and the opening of p. 228, for the positive and negative radial harmonic powers on an annulus and the regular choice on a disk. Weak flux matching, the exact removal of each shell, sparse-mode reconstruction and the stopping test are deductions here.
