# Eigenvalue expansion for long-wave bending of 3D scroll waves in excitable media

Sandstede and Scheel propose that the bending and torsion stiffness of a scroll-wave filament should follow from continuing the planar spiral's neutral eigenvalues in a Fourier variable along the filament. It is open whether this continuation holds for small wavenumbers $k$, with the expansion in $k^2$ whose coefficients give the filament tension as a real part.

**Setting.** Consider $\partial_t\mathbf{u}=\mathbf{D}\Delta\mathbf{u}+\mathbf{f}(\mathbf{u})$ for $\mathbf{u}(x,t)\in\mathbb{R}^\ell$, $\ell\ge 2$, with smooth $\mathbf{f}$ and a constant real symmetric positive semidefinite diffusion matrix $\mathbf{D}\ne 0$. Suppose the planar system ($x\in\mathbb{R}^2$) has a rigidly rotating spiral wave with angular velocity $\omega>0$, with linearization $\mathcal{L}$ in the co-rotating frame, Goldstone modes $\mathbf{V}^{(n)}$ with $\mathcal{L}\mathbf{V}^{(n)}=\mathrm{i}n\omega\mathbf{V}^{(n)}$ and response functions $\mathbf{W}^{(n)}$, $n\in\{0,1,-1\}$, normalized by $\langle\mathbf{W}^{(j)},\mathbf{V}^{(m)}\rangle=\delta_{jm}$, as on the linked page. Assume the spiral is spectrally stable in the sense of Sandstede and Scheel: in their spaces of functions with small exponential radial growth the essential spectrum of $\mathcal{L}$ lies in the open left half-plane, and the only spectrum on the closed right half-plane consists of the simple eigenvalues $0$ and $\pm\mathrm{i}\omega$. The straight scroll wave in $\mathbb{R}^3$ is the spiral extended trivially along the $z$-axis, its filament; perturbations proportional to $e^{\mathrm{i}kz}$ are governed by $\mathcal{L}_k=\mathcal{L}-k^2\mathbf{D}$ on the same spaces.

**Question.** Is there $k_0>0$ such that for $0<|k|<k_0$ the operator $\mathcal{L}_k$ has simple eigenvalues $\lambda_n(k)$, $n\in\{0,1,-1\}$, depending smoothly on $k^2$, with

$$\lambda_n(k)=\mathrm{i}n\omega-k^2\bigl\langle\mathbf{W}^{(n)},\mathbf{D}\,\mathbf{V}^{(n)}\bigr\rangle+O(k^4)$$

for each such $n$? The coefficient $\langle\mathbf{W}^{(1)},\mathbf{D}\mathbf{V}^{(1)}\rangle$ is the complex translation coefficient of the filament. Its real part $b_2$ is the filament tension, and its imaginary part describes a drift across the direction of the bending.

## What would settle it

A rigorous spectral perturbation theorem for $\mathcal{L}_k$ in the Sandstede–Scheel function spaces (or on large disks with Neumann conditions, uniformly in the radius) establishing the continuation and the expansion; or a spiral satisfying the hypotheses for which a continued eigenvalue has a different $k^2$ coefficient or fails to exist.

## Status

Status (as of 2026-12-12): Open problem as posed by Sandstede and Scheel (2023, Section 12.3 "Open problems" of arXiv:2002.10352v3, paragraph "Beyond spirals"). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Sandstede and Scheel expect that scroll waves and twisted scroll waves can be analyzed like planar spirals. The motion of the filament, which generalizes the motion of a spiral's tip, should then follow a partial differential equation, and its bending and torsion stiffness should come from continuing the spiral's extended point spectrum in a Fourier variable along the filament. Their memoir shows that in typical stable scenarios the essential spectrum has strictly negative real part in spaces of functions with small exponential radial growth, which is why the hypothesis is posed there and not in $L^2(\mathbb{R}^2)$. The $k^2$ coefficients above are those of formal first-order perturbation theory; Biktashev, Holden and Zhang introduced filament tension through response functions in this way, Keener derived filament equations of motion, and Henry and Hakim computed linear stability spectra of scroll waves numerically for a two-variable model. These are formal or numerical results.

## Depends on

- [Response-function drift forces for spiral waves](response-function-drift-forces-for-spiral-waves.md)

## Proof depends on

None.

## Expansion

Use the planar spiral, its Goldstone modes and response functions, the weighted spaces of Sandstede and Scheel, and the operators $\mathcal L_k$. Show that the response functions define bounded functionals on these weighted spaces, so that the pairings in the question converge. The question asks for constants $k_0>0$, $C\ge0$ and branches $s\mapsto\lambda_n(s)$ smooth for $0\le s<k_0^2$, one for each $n\in\{0,1,-1\}$, with $\lambda_n(0)=\mathrm{i}n\omega$. For every $0<|k|<k_0$, require that $\lambda_n(k^2)$ be a simple eigenvalue of $\mathcal L_k$ and that $|\lambda_n(k^2)-(\mathrm{i}n\omega-k^2\langle\mathbf W^{(n)},\mathbf D\mathbf V^{(n)}\rangle)|\le C k^4$.

## Sources

- B. Sandstede and A. Scheel, *Spiral waves: linear and nonlinear theory*, Memoirs of the American Mathematical Society 285, no. 1413 (2023); Section 12.3 in arXiv:2002.10352v3. <https://doi.org/10.1090/memo/1413>
- V. N. Biktashev, A. V. Holden and H. Zhang, *Tension of organizing filaments of scroll waves*, Philosophical Transactions of the Royal Society A 347 (1994), 611–630. <https://doi.org/10.1098/rsta.1994.0070>
- J. P. Keener, *The dynamics of three-dimensional scroll waves in excitable media*, Physica D 31 (1988), 269–276. <https://doi.org/10.1016/0167-2789(88)90080-2>
- H. Henry and V. Hakim, *Scroll waves in isotropic excitable media: linear instabilities, bifurcations, and restabilized states*, Physical Review E 65 (2002), 046235. <https://doi.org/10.1103/PhysRevE.65.046235>
