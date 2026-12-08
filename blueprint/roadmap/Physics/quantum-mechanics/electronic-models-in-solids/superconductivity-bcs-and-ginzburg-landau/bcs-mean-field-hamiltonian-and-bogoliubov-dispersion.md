# BCS mean-field pairing Hamiltonian and Bogoliubov quasiparticle dispersion

The Bardeen–Cooper–Schrieffer mean-field Hamiltonian couples time-reversed electron states $(\mathbf{k}\uparrow, -\mathbf{k}\downarrow)$ through a complex pairing gap $\Delta$ and diagonalizes by a unitary Bogoliubov transformation to quasiparticles with gapped dispersion $E_{\mathbf{k}} = \sqrt{\xi_{\mathbf{k}}^2 + |\Delta|^2}$.

Let $\xi_{\mathbf{k}} = \varepsilon_{\mathbf{k}} - \mu \in \mathbb{R}$ be the single-electron band energy measured from the chemical potential $\mu$ (satisfying $\xi_{-\mathbf{k}} = \xi_{\mathbf{k}}$), and let $\Delta \in \mathbb{C}$ be the uniform spin-singlet $s$-wave pairing order parameter. For momentum modes $\mathbf{k}$ in a finite quantization grid with canonical fermionic creation and annihilation operators $c_{\mathbf{k}\sigma}^\dagger, c_{\mathbf{k}\sigma}$, the **BCS mean-field Hamiltonian** is

$$
H_{\mathrm{BCS}} = \sum_{\mathbf{k},\sigma \in \{\uparrow,\downarrow\}} \xi_{\mathbf{k}} c_{\mathbf{k}\sigma}^\dagger c_{\mathbf{k}\sigma} - \sum_{\mathbf{k}} \big(\Delta\,c_{\mathbf{k}\uparrow}^\dagger c_{-\mathbf{k}\downarrow}^\dagger + \overline{\Delta}\,c_{-\mathbf{k}\downarrow} c_{\mathbf{k}\uparrow}\big) + C_0,
$$

where $C_0 \in \mathbb{R}$ is a scalar condensation offset. In the two-component Nambu spinor basis $\Psi_{\mathbf{k}}$ pairing $c_{\mathbf{k}\uparrow}$ with $c_{-\mathbf{k}\downarrow}^\dagger$, each mode block is governed by the $2\times 2$ Hermitian **Bogoliubov–de Gennes matrix**

$$
h_{\mathrm{BdG}}(\mathbf{k}) = \begin{pmatrix} \xi_{\mathbf{k}} & -\Delta \\ -\overline{\Delta} & -\xi_{\mathbf{k}} \end{pmatrix}.
$$

Its eigenvalues are $\pm E_{\mathbf{k}}$, defining the **Bogoliubov quasiparticle dispersion**

$$
E_{\mathbf{k}} = \sqrt{\xi_{\mathbf{k}}^2 + |\Delta|^2} \ge |\Delta|.
$$

For $E_{\mathbf{k}} > 0$, choosing Bogoliubov coherence factors with $u_{\mathbf{k}} \ge 0$, $|u_{\mathbf{k}}|^2 + |v_{\mathbf{k}}|^2 = 1$, and exact relative phase $u_{\mathbf{k}} v_{\mathbf{k}} = \Delta / (2 E_{\mathbf{k}})$ (so $\arg(v_{\mathbf{k}}/u_{\mathbf{k}}) = \arg\Delta$ whenever $\Delta \ne 0$ and $u_{\mathbf{k}} > 0$):

$$
u_{\mathbf{k}} = \sqrt{\frac{1}{2}\left(1 + \frac{\xi_{\mathbf{k}}}{E_{\mathbf{k}}}\right)}, \qquad v_{\mathbf{k}} = \frac{\Delta}{|\Delta|}\sqrt{\frac{1}{2}\left(1 - \frac{\xi_{\mathbf{k}}}{E_{\mathbf{k}}}\right)} \quad (\Delta \ne 0),
$$

defines canonical quasiparticle operators

$$
\gamma_{\mathbf{k}\uparrow} = u_{\mathbf{k}} c_{\mathbf{k}\uparrow} - v_{\mathbf{k}} c_{-\mathbf{k}\downarrow}^\dagger, \qquad \gamma_{-\mathbf{k}\downarrow} = u_{\mathbf{k}} c_{-\mathbf{k}\downarrow} + v_{\mathbf{k}} c_{\mathbf{k}\uparrow}^\dagger,
$$

which bring $H_{\mathrm{BCS}}$ into diagonal quasiparticle form:

$$
H_{\mathrm{BCS}} = E_{\mathrm{gs}} + \sum_{\mathbf{k},\sigma \in \{\uparrow,\downarrow\}} E_{\mathbf{k}}\gamma_{\mathbf{k}\sigma}^\dagger\gamma_{\mathbf{k}\sigma}.
$$

## Context

Microscopic mean-field foundation of conventional $s$-wave superconductivity. A nonzero gap $|\Delta| > 0$ enforces a minimum excitation energy $2|\Delta|$ to break a Cooper pair into two Bogoliubov quasiparticles.

## Depends on

- [Fermi–Dirac occupation of independent modes](../../../quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md)
- [Fermionic creation and annihilation operators](../../finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)

## Proof depends on

None.

## Expansion

Check that $h_{\mathrm{BdG}}(\mathbf{k})^2 = (\xi_{\mathbf{k}}^2 + |\Delta|^2)I_2$ and that the Bogoliubov transformation is unitary ($|u_{\mathbf{k}}|^2 + |v_{\mathbf{k}}|^2 = 1$), preserving canonical fermionic anticommutation relations and diagonalizing each $(\mathbf{k}\uparrow, -\mathbf{k}\downarrow)$ block.

## Sources

- J. Bardeen, L. N. Cooper and J. R. Schrieffer, "Theory of Superconductivity", *Physical Review* 108, 1175–1204 (1957), [doi.org](https://doi.org/10.1103/PhysRev.108.1175).
- M. Tinkham, *Introduction to Superconductivity*, 2nd ed. (McGraw-Hill, 1996; Dover, 2004), Chapter 3, Sections 3.2–3.5.
