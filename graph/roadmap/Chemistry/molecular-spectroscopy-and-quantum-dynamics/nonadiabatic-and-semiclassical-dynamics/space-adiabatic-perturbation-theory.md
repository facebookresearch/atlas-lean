# Panati-Spohn-Teufel Space-Adiabatic Perturbation Theorem

For molecular Hamiltonians whose electronic part has a spectral band isolated by a gap, there is an almost-invariant subspace and a unitary map to a reference space on which the nuclear dynamics is generated, to any order in the mass-ratio parameter, by an explicit effective Hamiltonian containing the Berry connection.

**Setting.** Let $d\ge1$, let $\mathcal{H}_f$ be a separable Hilbert space, and let $0<\varepsilon\le1$, where $\varepsilon^2$ is the electron-to-nuclear mass ratio. Let $H_0:\mathbb{R}^{2d}\to\mathcal{L}(\mathcal{D},\mathcal{H}_f)$ be a smooth operator-valued symbol, $z=(q,p)$, with $H_0(z)$ self-adjoint on a fixed dense domain $\mathcal{D}$ and belonging to a Hoermander-type symbol class (all derivatives bounded by powers of $\langle p\rangle$ in the graph norm of $\mathcal{D}$). Let $H^\varepsilon$ be its Weyl quantization on $L^2(\mathbb{R}^d)\otimes\mathcal{H}_f$, with $p$ quantized as $-i\varepsilon\nabla_q$. Assume a gap condition: $\sigma(H_0(z))=\sigma_*(z)\cup\sigma_{\mathrm{rest}}(z)$ with $\sup_z\sup\sigma_*(z)<\infty$ and $\inf_z\mathrm{dist}(\sigma_*(z),\sigma_{\mathrm{rest}}(z))>0$, let $\pi_0(z)$ be the spectral projection onto $\sigma_*(z)$, assume $\pi_0(z)$ has constant finite rank $m$, and assume there is a smooth unitary-valued symbol $u_0(z)$ with $u_0(z)\pi_0(z)u_0(z)^{*}=\pi_r$ for a fixed rank-$m$ projection $\pi_r$ on $\mathcal{H}_f$.

**Statement.** There exist an orthogonal projection $\Pi^\varepsilon$ and a unitary $U^\varepsilon$ on $L^2(\mathbb{R}^d)\otimes\mathcal{H}_f$ with

$$
\|[H^\varepsilon,\Pi^\varepsilon]\|=O(\varepsilon^\infty),\qquad U^\varepsilon\Pi^\varepsilon(U^\varepsilon)^{*}=\Pi_{\mathrm{ref}}:=I\otimes\pi_r,
$$

and, for every $n\ge0$, a self-adjoint effective Hamiltonian $\hat h^{(n)}$ on $\mathrm{Ran}\,\Pi_{\mathrm{ref}}\cong L^2(\mathbb{R}^d)\otimes\mathbb{C}^m$, the Weyl quantization of $h^{(n)}=h_0+\varepsilon h_1+\dots+\varepsilon^nh_n$ with explicitly computable symbols $h_j$, such that for all $t\in\mathbb{R}$

$$
\Bigl\|\Bigl(e^{-iH^\varepsilon t}-(U^\varepsilon)^{*}e^{-i\hat h^{(n)}t}U^\varepsilon\Bigr)\Pi^\varepsilon\Bigr\|\le C_n\,\varepsilon^{n+1}(1+|t|).
$$

Here $h_0=\pi_ru_0H_0u_0^{*}\pi_r$. In the Born-Oppenheimer case $H_0(q,p)=\tfrac12|p|^2+H_e(q)$ with a nondegenerate isolated electronic eigenvalue $E(q)$ and smooth normalized eigenvector $\varphi(q)$, one has $h_0=\tfrac12|p|^2+E(q)$ and $h_1(q,p)=-p\cdot\mathcal{A}(q)$ with Berry connection $\mathcal{A}(q)=i\langle\varphi(q),\nabla_q\varphi(q)\rangle$, so that $h_0+\varepsilon h_1=\tfrac12|p-\varepsilon\mathcal{A}(q)|^2+E(q)+O(\varepsilon^2)$.

## Context

Space-adiabatic perturbation theory is the rigorous form of the Born-Oppenheimer approximation with all nonadiabatic corrections: it derives geometric (Berry) vector potentials, Born-Huang terms and higher corrections to nuclear motion on a single electronic surface or an isolated group of surfaces.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof works at the level of symbols with the Moyal product: one constructs a formal Moyal projection $\pi=\pi_0+\varepsilon\pi_1+\dots$ with $\pi\star\pi=\pi$ and $[H_0,\pi]_\star=0$ order by order, using the gap to solve the commutator equations, and a Moyal unitary $u=u_0+\varepsilon u_1+\dots$ intertwining $\pi$ with $\pi_r$. Borel resummation and quantization give $\Pi^\varepsilon$ and $U^\varepsilon$ with $O(\varepsilon^\infty)$ errors, using the Calderon-Vaillancourt theorem for operator-valued symbols and a Riesz-formula correction to make $\Pi^\varepsilon$ an exact projection. The effective symbol is $h=\pi_r\,u\star H_0\star u^{*}\pi_r$, and the time-dependent bound follows from Duhamel's formula, since the generator commutes with $\Pi^\varepsilon$ up to $O(\varepsilon^{n+1})$ on the relevant symbol level. Prerequisites include operator-valued Weyl calculus, the Moyal product with remainder estimates, Borel summation of symbol series, and Calderon-Vaillancourt bounds.

## Sources

- [G. Panati, H. Spohn, S. Teufel, Space-Adiabatic Perturbation Theory, Adv. Theor. Math. Phys. 7, 145-204 (2003)](https://doi.org/10.4310/ATMP.2003.v7.n1.a6)
- [S. Teufel, Adiabatic Perturbation Theory in Quantum Dynamics, Lecture Notes in Mathematics 1821, Springer (2003)](https://doi.org/10.1007/b13355)
