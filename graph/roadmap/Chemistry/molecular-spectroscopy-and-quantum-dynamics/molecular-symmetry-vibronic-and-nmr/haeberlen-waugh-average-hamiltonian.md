# Haeberlen-Waugh Average Hamiltonian

For a cyclic periodic radiofrequency sequence, stroboscopic spin evolution is generated exactly by an average Hamiltonian given by the Magnus series of the toggling-frame Hamiltonian; time-symmetric cycles have vanishing odd-order terms, and the WAHUHA cycle averages homonuclear dipolar coupling to zero at zeroth order.

Let $\mathcal H$ be a finite-dimensional spin space, $H_{\mathrm{int}}$ a time-independent Hermitian internal Hamiltonian, and $H_{\mathrm{rf}}(t)$ a piecewise-continuous Hermitian control Hamiltonian, periodic with period $t_c>0$, whose propagator $U_{\mathrm{rf}}(t)=\mathcal T\exp(-i\int_0^tH_{\mathrm{rf}})$ satisfies $U_{\mathrm{rf}}(t_c)=\mathbf 1$ ($\hbar=1$). Define the toggling-frame Hamiltonian $\tilde H(t)=U_{\mathrm{rf}}(t)^\dagger H_{\mathrm{int}}U_{\mathrm{rf}}(t)$. Then the full propagator satisfies $U(nt_c)=\tilde U(t_c)^n$ for all $n\in\mathbb N$, with $\tilde U(t_c)=\mathcal T\exp(-i\int_0^{t_c}\tilde H)$. If $t_c\|H_{\mathrm{int}}\|<\pi$ (operator norm), the Magnus series converges and $U(nt_c)=\exp(-int_c\bar H)$ with $\bar H=\sum_{k\ge0}\bar H^{(k)}$, $\bar H^{(k)}$ homogeneous of degree $k+1$ in $H_{\mathrm{int}}$,

$$
\bar H^{(0)}=\frac1{t_c}\int_0^{t_c}\tilde H(t)\,dt,\qquad \bar H^{(1)}=\frac{-i}{2t_c}\int_0^{t_c}dt_2\int_0^{t_2}dt_1\,[\tilde H(t_2),\tilde H(t_1)].
$$

If $\tilde H(t_c-t)=\tilde H(t)$ for all $t\in[0,t_c]$, then $\bar H^{(k)}=0$ for every odd $k$. For $N$ like spins with secular dipolar Hamiltonian $H_D=\sum_{j<k}d_{jk}(3I_{jz}I_{kz}-I_j\cdot I_k)$ and an ideal-pulse cycle (such as WAHUHA) during which the toggling-frame image of $I_z$ is, up to sign, $I_x$, $I_y$ and $I_z$ each for total time $t_c/3$, one has $\bar H_D^{(0)}=0$.

## Context

Average Hamiltonian theory is the organizing principle of multiple-pulse NMR, explaining dipolar decoupling, recoupling, and the design of robust pulse sequences.

## Depends on

None.

## Proof depends on

None.

## Expansion

Periodicity and cyclicity give $U_{\mathrm{rf}}(t+t_c)=U_{\mathrm{rf}}(t)$, so $\tilde H$ is periodic and $U(t)=U_{\mathrm{rf}}(t)\tilde U(t)$ yields the stroboscopic identity. Convergence uses the Moan-Niesen bound $\int_0^{t_c}\|\tilde H\|<\pi$ together with $\|\tilde H(t)\|=\|H_{\mathrm{int}}\|$. For symmetric cycles, scaling $H_{\mathrm{int}}\mapsto\lambda H_{\mathrm{int}}$ and time reversal show $\tilde U_\lambda(t_c)^{-1}=\tilde U_{-\lambda}(t_c)$, so the Magnus exponent is odd in $\lambda$ and terms of even degree $k+1$ vanish. The WAHUHA claim averages $3I_{ju}I_{ku}$ over $u\in\{x,y,z\}$ to $I_j\cdot I_k$. Prerequisites are the Magnus expansion with its convergence theorem and time-ordered exponentials of piecewise-continuous operator families.

## Sources

- U. Haeberlen, J. S. Waugh, Coherent Averaging Effects in Magnetic Resonance, Phys. Rev. 175, 453-467 (1968), [doi:10.1103/PhysRev.175.453](https://doi.org/10.1103/PhysRev.175.453)
- J. S. Waugh, L. M. Huber, U. Haeberlen, Approach to High-Resolution NMR in Solids, Phys. Rev. Lett. 20, 180-182 (1968), [doi:10.1103/PhysRevLett.20.180](https://doi.org/10.1103/PhysRevLett.20.180)
