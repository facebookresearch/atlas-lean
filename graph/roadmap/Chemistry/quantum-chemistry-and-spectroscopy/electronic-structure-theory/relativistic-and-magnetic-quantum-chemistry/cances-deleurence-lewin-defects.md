# Cances-Deleurence-Lewin Local Defects in Crystals

In the reduced Hartree-Fock model of an insulating crystal, a local defect of any charge distribution is described by a minimizer of a renormalized energy for the change of density matrix relative to the perfect crystal, which solves a self-consistent equation at fixed Fermi level.

Let $\mathcal{R}\subset\mathbb{R}^3$ be a Bravais lattice with unit cell $\Gamma$, and let $\mu_{\mathrm{per}}\ge 0$ be $\mathcal{R}$-periodic, in $L^2_{\mathrm{loc}}$, with $\int_\Gamma\mu_{\mathrm{per}}=N_{\mathrm{c}}\in\mathbb{N}$. Let $\gamma^0$ be the periodic reduced Hartree-Fock ground state, $\gamma^0=\mathbf{1}_{(-\infty,\varepsilon_F)}(H^0)$ with $H^0=-\frac12\Delta+V_{\mathrm{per}}$, where $V_{\mathrm{per}}$ is the periodic solution of $-\Delta V_{\mathrm{per}}=4\pi(\rho_{\gamma^0}-\mu_{\mathrm{per}})$. Assume the crystal is an insulator: the $N_{\mathrm{c}}$-th and $(N_{\mathrm{c}}+1)$-th Bloch bands of $H^0$ do not overlap, and $\varepsilon_F$ lies strictly inside the gap between them. Write $D(f,g)=\iint\overline{f(x)}g(y)|x-y|^{-1}\,dx\,dy$.

For a bounded self-adjoint $Q$ put $Q^{++}=(1-\gamma^0)Q(1-\gamma^0)$ and $Q^{--}=\gamma^0Q\gamma^0$, and let $\mathcal{K}$ be the set of $Q$ with $-\gamma^0\le Q\le 1-\gamma^0$, $Q$ and $|\nabla|Q$ Hilbert-Schmidt, and $Q^{\pm\pm}$ and $|\nabla|Q^{\pm\pm}|\nabla|$ trace class. Each $Q\in\mathcal{K}$ has a density $\rho_Q\in L^2(\mathbb{R}^3)$ with $D(\rho_Q,\rho_Q)<\infty$. For a defect charge $\nu\in L^1(\mathbb{R}^3)\cap L^2(\mathbb{R}^3)$, real-valued, define

$$
\mathcal{F}^\nu(Q)=\operatorname{Tr}\big(|H^0-\varepsilon_F|^{1/2}(Q^{++}-Q^{--})|H^0-\varepsilon_F|^{1/2}\big)-D(\rho_Q,\nu)+\frac12D(\rho_Q,\rho_Q).
$$

**Theorem.** $\mathcal{F}^\nu$ is bounded below on $\mathcal{K}$ and attains its infimum. All minimizers have the same density $\bar\rho$, and every minimizer $\bar Q$ satisfies

$$
\bar Q=\mathbf{1}_{(-\infty,\varepsilon_F)}\big(H_{\bar Q}\big)-\gamma^0+\delta,\qquad H_{\bar Q}=H^0+(\bar\rho-\nu)*\frac{1}{|x|},
$$

where $\delta$ is a finite-rank operator with $0\le\delta\le\mathbf{1}_{\{\varepsilon_F\}}(H_{\bar Q})$.

## Context

Point defects, impurities and vacancies control the electronic and optical properties of materials. This framework gives a mathematically well-posed mean-field model of a single defect in an infinite crystal, including the polarization of the surrounding medium, without supercell artifacts.

## Depends on

None.

## Proof depends on

None.

## Expansion

The first term of $\mathcal{F}^\nu$ is the renormalized kinetic-plus-periodic energy relative to $\gamma^0$, nonnegative by the constraint, since $Q^{++}\ge 0\ge Q^{--}$; it controls $Q$ and $|\nabla|Q$ in Hilbert-Schmidt norm thanks to the gap. The density map $Q\mapsto\rho_Q$ is continuous into the Coulomb space, so $\mathcal{F}^\nu$ is bounded below after completing the square in $D$. A minimizing sequence is bounded in the natural Banach space, weakly-$*$ precompact, and the functional is weakly lower semicontinuous; the constraint set is closed and convex, giving a minimizer. Strict convexity of $\rho\mapsto D(\rho,\rho)$ gives uniqueness of the density, and first-order optimality over the convex set yields the self-consistent equation, with $\delta$ supported on the finite-dimensional eigenspace at $\varepsilon_F$ because $\varepsilon_F$ is outside the essential spectrum of $H_{\bar Q}$. Prerequisites are the periodic reduced Hartree-Fock ground state and its Bloch decomposition, trace-class density estimates for operators off-diagonal relative to $\gamma^0$, and Hardy-Littlewood-Sobolev bounds on the Coulomb space.

## Sources

- [E. Cances, A. Deleurence and M. Lewin, A new approach to the modeling of local defects in crystals: the reduced Hartree-Fock case, Commun. Math. Phys. 281 (2008) 129-177](https://doi.org/10.1007/s00220-008-0481-x)
