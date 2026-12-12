# Herzberg-Teller Vibronic Intensity-Borrowing Theorem

To first order in the vibronic coupling, a symmetry-forbidden electronic transition acquires a transition moment linear in non-totally-symmetric normal coordinates, borrowed from allowed transitions, so its bands appear as false origins one quantum of such a mode away from the forbidden origin.

Let $H_{\mathrm{el}}(Q)$ be the clamped-nuclei electronic Hamiltonian of a molecule with point group $\mathcal G$ at nuclear configuration $Q = (Q_1, \dots, Q_n)$ in normal coordinates of the ground state, with $H_{\mathrm{el}}(Q) = H_0 + \sum_k Q_k h_k + O(|Q|^2)$, $h_k = (\partial H_{\mathrm{el}}/\partial Q_k)_{Q=0}$. Let $|0\rangle, |e\rangle$ be real, nondegenerate, isolated eigenstates of $H_0$ with energies $E_0, E_e$, let $\{|s\rangle\}$ be the other real eigenstates with $E_s \ne E_0, E_e$, and let $\mu$ be the electronic dipole operator. Then the adiabatic electronic transition moment $M(Q) = \langle 0(Q)|\mu|e(Q)\rangle$ satisfies

$$
M(Q) = \langle 0|\mu|e\rangle + \sum_k Q_k M_k + O(|Q|^2), \qquad M_k = \sum_{s \ne e}\frac{\langle 0|\mu|s\rangle\langle s|h_k|e\rangle}{E_e - E_s} + \sum_{s \ne 0}\frac{\langle 0|h_k|s\rangle\langle s|\mu|e\rangle}{E_0 - E_s}.
$$

Since $Q_k$ and $h_k$ transform by the irreducible representation $\Gamma_k$, $M_k \ne 0$ requires that $\Gamma_0 \otimes \Gamma_\mu \otimes \Gamma_k \otimes \Gamma_e$ contain the totally symmetric representation for some dipole component $\Gamma_\mu$. If the transition is symmetry forbidden, $\langle 0|\mu|e\rangle = 0$, then to first order the vibronic moment is $\sum_k M_k\langle v'|Q_k|v''\rangle$ and only non-totally-symmetric modes contribute. If in addition the vibrational states are harmonic product states with the same normal coordinates and the same frequency of mode $k$ in both electronic states, then from $v'' = 0$ mode $k$ contributes only to upper levels with $v'_k = 1$, giving false origins displaced by one quantum of mode $k$ from the forbidden $0$-$0$ position.

## Context

Herzberg-Teller coupling explains the observed vibronic structure of symmetry-forbidden transitions, such as the near-ultraviolet band of benzene, and is the standard framework for intensity borrowing in electronic spectroscopy.

## Depends on

None.

## Proof depends on

None.

## Expansion

First-order Rayleigh-Schrodinger perturbation theory for isolated nondegenerate eigenvalues gives $|e(Q)\rangle = |e\rangle + \sum_k Q_k\sum_{s\ne e}|s\rangle\langle s|h_k|e\rangle/(E_e - E_s) + O(|Q|^2)$ and the analogous expansion of $|0(Q)\rangle$; reality of the states lets the bra coefficients be written as $\langle 0|h_k|s\rangle$. The selection rule follows from invariance of $H_{\mathrm{el}}(Q)$ under simultaneous symmetry operations on electrons and nuclei, so $h_k$ transforms as $Q_k$, and from the vanishing theorem for matrix elements of non-invariant products. The harmonic selection uses $\langle 1|Q|0\rangle \ne 0$ and $\langle v|Q|0\rangle = 0$ for $v \ne 1$. Prerequisites: analytic perturbation theory for isolated eigenvalues with convergent sums over states, the Wigner-Eckart vanishing theorem for finite groups, and harmonic-oscillator position matrix elements.

## Sources

- G. Herzberg, E. Teller, Schwingungsstruktur der Elektronenubergange bei mehratomigen Molekulen, Z. Phys. Chem. B 21, 410-446 (1933), [doi:10.1515/zpch-1933-2136](https://doi.org/10.1515/zpch-1933-2136)
