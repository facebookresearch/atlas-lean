# Einstein-Brillouin-Keller Torus Quantization Theorem

An invariant Lagrangian torus of an integrable system carries a single-valued semiclassical eigenfunction exactly when the action of every cycle equals Planck's constant times an integer plus a quarter of its Maslov index, and each such energy lies within second order of the true spectrum.

Let $d\ge1$, $\hbar\in(0,1]$, and let $H_\hbar=-\frac{\hbar^2}{2}\Delta+V$ on $L^2(\mathbb{R}^d)$ with $V\in C^\infty(\mathbb{R}^d;\mathbb{R})$ bounded below, with classical Hamiltonian $h(q,p)=\tfrac12|p|^2+V(q)$. Let $\Lambda\subset T^{*}\mathbb{R}^d$ be a compact embedded Lagrangian torus invariant under the flow of $h$ and contained in the energy shell $h=E$. For a closed curve $\Gamma$ on $\Lambda$ let $\oint_\Gamma p\cdot dq$ be its action and $\mu(\Gamma)\in\mathbb{Z}$ its Maslov index, the signed intersection number of $\Gamma$ with the caustic set where the projection $\Lambda\to\mathbb{R}^d$ is singular; both depend only on the homology class of $\Gamma$. Let $\Gamma_1,\dots,\Gamma_d$ be a basis of $H_1(\Lambda;\mathbb{Z})$.

(i) There exists a Lagrangian state on $\Lambda$, that is, a family $u_\hbar\in L^2(\mathbb{R}^d)$ given microlocally by Maslov's canonical operator applied to a smooth nonvanishing half-density on $\Lambda$ with $\|u_\hbar\|=1$, if and only if

$$
\frac{1}{2\pi\hbar}\oint_{\Gamma_k}p\cdot dq-\frac{\mu(\Gamma_k)}{4}\in\mathbb{Z},\qquad k=1,\dots,d,
$$

that is $\oint_{\Gamma_k}p\cdot dq=2\pi\hbar\bigl(n_k+\mu(\Gamma_k)/4\bigr)$ with $n_k\in\mathbb{Z}$.

(ii) If these conditions hold, the half-density can be chosen invariant under the flow, and then $\|(H_\hbar-E)u_\hbar\|_{L^2}\le C\hbar^2$ with $C$ independent of $\hbar$. Consequently $H_\hbar$ has spectrum in $[E-C\hbar^2,E+C\hbar^2]$.

In particular, for an integrable system with action variables $I=(I_1,\dots,I_d)$ defined near a family of such tori and Hamiltonian $h=\mathcal{E}(I)$, the energies $\mathcal{E}\bigl(\hbar(n+\mu/4)\bigr)$, with $n\in\mathbb{Z}^d$ and $\mu=(\mu(\Gamma_k))_k$, are within $O(\hbar^2)$ of the spectrum of $H_\hbar$, uniformly for quantizing tori in a compact set.

## Context

EBK quantization extends the Bohr-Sommerfeld rule to nonseparable multidimensional systems and is the basis of semiclassical assignments of vibrational spectra of polyatomic molecules and of rovibrational levels in near-integrable regimes.

## Depends on

None.

## Proof depends on

None.

## Expansion

Locally over regions where $\Lambda$ projects diffeomorphically, a Lagrangian state has the WKB form $a(q)e^{i\varphi(q)/\hbar}$ with $d\varphi=p\cdot dq$ on $\Lambda$; near caustics one switches to mixed position-momentum representations through the Fourier transform, which introduces the phase factors $e^{\mp i\pi/4}$ counted by the Maslov index. Gluing these local pieces into a global state is possible exactly when the total phase $\hbar^{-1}\oint_\Gamma p\cdot dq-\pi\mu(\Gamma)/2$ is a multiple of $2\pi$ around every cycle, which is the EBK condition. The transport equation for the amplitude is solved by an invariant half-density, and since the Schroedinger operator has vanishing subprincipal symbol the remainder is $O(\hbar^2)$; the spectral theorem converts the quasimode bound into the spectral statement. Prerequisites include Lagrangian submanifolds, the Maslov class and canonical operator, Fourier integral representations near caustics, transport equations along the flow, and the spectral theorem.

## Sources

- [J. B. Keller, Corrected Bohr-Sommerfeld quantum conditions for nonseparable systems, Ann. Phys. 4, 180-188 (1958)](https://doi.org/10.1016/0003-4916%2858%2990032-0)
