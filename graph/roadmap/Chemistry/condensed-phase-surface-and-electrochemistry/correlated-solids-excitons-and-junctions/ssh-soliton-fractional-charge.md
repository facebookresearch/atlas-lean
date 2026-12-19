# Soliton Fractional Charge in Polyacetylene (Jackiw–Rebbi / Su–Schrieffer)

In the continuum model of polyacetylene, the Dirac Hamiltonian in a dimerization kink has exactly one normalizable zero-energy midgap state, and charge-conjugation symmetry assigns the soliton fermion number $\pm\tfrac12$ per spin, giving charged spinless or neutral spin-$\tfrac12$ solitons.

Let $v_F>0$, $\Delta_0>0$, $\xi=\hbar v_F/\Delta_0$ and $\Delta(x)=\Delta_0\tanh(x/\xi)$. On $L^{2}(\mathbb R;\mathbb C^{2})$ consider the self-adjoint Dirac operator of the Takayama–Lin-Liu–Maki continuum model,

$$
h_\Delta=-i\hbar v_F\,\sigma_3\frac{d}{dx}+\Delta(x)\,\sigma_1 ,
$$

with Pauli matrices $\sigma_1,\sigma_2,\sigma_3$.

**Theorem.** (i) $\sigma_2h_\Delta\sigma_2=-h_\Delta$, so the spectrum of $h_\Delta$ is symmetric about $0$. (ii) The spectrum of $h_\Delta$ is $(-\infty,-\Delta_0]\cup\{0\}\cup[\Delta_0,\infty)$, and $0$ is a simple eigenvalue with normalized eigenvector

$$
\psi_0(x)=\frac{1}{\sqrt{2\xi}}\,\mathrm{sech}\Big(\frac{x}{\xi}\Big)\,\frac{1}{\sqrt2}\begin{pmatrix}1\\-i\end{pmatrix},
$$

which satisfies $\sigma_2\psi_0=-\psi_0$; there are no other eigenvalues in $(-\Delta_0,\Delta_0)$. (iii) Define the fermion number of a state in which all negative-energy levels are filled by the charge-conjugation-symmetric regularization, relative to the uniformly dimerized background $\Delta\equiv\Delta_0$. Then the kink states with $\psi_0$ empty and filled have fermion number $-\tfrac12$ and $+\tfrac12$ respectively, per spin species. (iv) Consequently, for spin-$\tfrac12$ electrons, the soliton with midgap occupancy $0$, $1$ or $2$ has charge $+e$, $0$ or $-e$ and spin $0$, $\tfrac12$ or $0$.

## Context

Midgap solitons explain the spinless charge carriers and neutral spin defects observed in doped and undoped trans-polyacetylene; the same index mechanism underlies fractional charge in conjugated polymers of other commensurabilities and topological end states in chain molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

Conjugation by $\sigma_2$ reverses the signs of $\sigma_1$ and $\sigma_3$, giving (i). For (ii), a zero mode satisfies $\hbar v_F\psi'=\Delta(x)\sigma_2\psi$, so $\psi=\exp(\mp\int_0^x\Delta/\hbar v_F)\chi$ with $\sigma_2\chi=\pm\chi$, and only the minus sign gives the normalizable solution $\mathrm{sech}(x/\xi)$. Squaring gives $h_\Delta^{2}=-\hbar^{2}v_F^{2}\partial_x^{2}+\Delta^{2}\mp\hbar v_F\Delta'$ on the $\sigma_2$-eigenspaces, namely a constant $\Delta_0^{2}$ and the reflectionless Pöschl–Teller operator $\Delta_0^{2}(1-2\,\mathrm{sech}^{2}(x/\xi))$ in units where $\hbar v_F=\Delta_0\xi$, whose only bound state lies at $0$. For (iii), spectral symmetry pairs states at $\pm E$, so the induced density of the filled sea differs from the background by exactly half of $|\psi_0|^{2}$. Prerequisites are self-adjointness of $h_\Delta$, the spectral theory of Pöschl–Teller operators, a rigorous definition of the regularized fermion number (eta-invariant or localized charge operators with vanishing fluctuations), and the self-consistency of the kink in the continuum energy functional.

## Sources

- R. Jackiw, C. Rebbi, Solitons with fermion number 1/2, Phys. Rev. D 13 (1976) 3398–3409. [doi:10.1103/PhysRevD.13.3398](https://doi.org/10.1103/PhysRevD.13.3398)
- H. Takayama, Y. R. Lin-Liu, K. Maki, Continuum model for solitons in polyacetylene, Phys. Rev. B 21 (1980) 2388–2393. [doi:10.1103/PhysRevB.21.2388](https://doi.org/10.1103/PhysRevB.21.2388)
