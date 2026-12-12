# Renner-Teller Vibronic Splitting

In a linear molecule in an electronic state with $|\Lambda|\ge 1$, axial symmetry forces the bending-induced splitting of the two electronic components to vanish to order $\rho^{2|\Lambda|}$; for $\Pi$ states the Renner parameter $\varepsilon$ splits bending levels by $\varepsilon\omega\sqrt{(v+1)^2-K^2}$ at first order.

Let $Q=(Q_x,Q_y)=\rho(\cos\phi,\sin\phi)$ be the mass-weighted degenerate bending coordinates and let the electronic Hamiltonian restricted to the diabatic pair $|\Lambda\rangle,|-\Lambda\rangle$ ($\Lambda\ge 1$ an integer) be a $2\times 2$ Hermitian matrix $W(Q)$ whose entries are real-analytic in $Q$ near $Q=0$. Assume covariance under rotations $R_\alpha$ about the molecular axis, under which $|\pm\Lambda\rangle\mapsto e^{\mp i\Lambda\alpha}|\pm\Lambda\rangle$, and under a reflection $\sigma_v$ exchanging $|\Lambda\rangle$ and $|-\Lambda\rangle$. Then there are real-analytic functions $V_0$ and $g$ of $\rho^2$ such that the two adiabatic potentials are

$$
V_\pm(\rho)=V_0(\rho^2)\pm\rho^{2\Lambda}\,|g(\rho^2)| .
$$

For a $\Pi$ state ($\Lambda=1$) with $V_0=\tfrac12\omega^2\rho^2$ and $|g|=\tfrac12\varepsilon\omega^2$ exactly (units $\hbar=1$, mass-weighted coordinates, $\omega>0$, $0\le\varepsilon<1$), so that $V_\pm=\tfrac12\omega^2\rho^2(1\pm\varepsilon)$, the vibronic Hamiltonian conserves $K=l+\Lambda_z$, where $l$ is the bending vibrational angular momentum. The unperturbed bending level $v\ge 0$, of degeneracy $2(v+1)$, contains the values $K$ with $|K|\le v+1$ and $K\equiv v+1 \pmod 2$, and its energies are

$$
E_{v,K,\pm}=\omega(v+1)\pm\tfrac12\varepsilon\omega\sqrt{(v+1)^2-K^2}+O(\varepsilon^2)\qquad(\varepsilon\to 0),
$$

each $|K|<v+1$ giving two levels and $|K|=v+1$ a single level with no first-order shift; levels with $\pm K$ remain exactly degenerate.

## Context

The Renner-Teller effect is the first-discovered vibronic instability of degenerate electronic states and governs the bending spectra of radicals such as $\mathrm{NH_2}$, $\mathrm{CCO}$ and $\mathrm{HCO}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the off-diagonal entry as a power series in $z=Q_x+iQ_y$ and $\bar z$: covariance forces $f(R_\alpha Q)=e^{2i\Lambda\alpha}f(Q)$, so only monomials $z^a\bar z^b$ with $a-b=2\Lambda$ survive, giving $f=z^{2\Lambda}g(\rho^2)$; diagonal entries are rotation invariant and equal by $\sigma_v$. For $\Lambda=1$, express $z^2=(a_-+a_+^\dagger)^2$ through circular ladder operators; within level $v$ only $2a_+^\dagger a_-$ contributes, coupling $|v,l,\Lambda{=}1\rangle$ to $|v,l+2,\Lambda{=}-1\rangle$ with matrix element $\tfrac12\varepsilon\omega\sqrt{(v+1)^2-K^2}$, $K=l+1$. Degenerate first-order perturbation theory diagonalizes these $2\times2$ blocks. Prerequisites are invariant theory for $SO(2)$-covariant analytic maps and degenerate Rayleigh-Schrodinger perturbation theory for the two-dimensional oscillator.

## Sources

- R. Renner, Zur Theorie der Wechselwirkung zwischen Elektronen- und Kernbewegung bei dreiatomigen, stabformigen Molekulen, Z. Phys. 92, 172-193 (1934), [doi:10.1007/BF01350054](https://doi.org/10.1007/BF01350054)
- J. A. Pople, H. C. Longuet-Higgins, Theory of the Renner effect in the NH2 radical, Mol. Phys. 1, 372-383 (1958), [doi:10.1080/00268975800100441](https://doi.org/10.1080/00268975800100441)
