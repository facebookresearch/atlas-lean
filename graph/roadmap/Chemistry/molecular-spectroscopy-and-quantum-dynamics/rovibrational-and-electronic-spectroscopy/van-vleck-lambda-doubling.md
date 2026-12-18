# Van Vleck Lambda-Doubling Theorem

In a diatomic molecule with nonzero electronic orbital projection, the twofold degeneracy of each rotational level is lifted by second-order coupling to remote Sigma states through the L-uncoupling operator; for a singlet Pi state the splitting is proportional to J(J+1).

Let a diatomic molecule have an isolated ${}^1\Pi$ electronic-vibrational level $|\Pi, v\rangle$ with energy $E_{\Pi v}$, described in a Hund's case (a) basis $|\Pi, \Lambda = \pm1, J, \Omega = \pm1, M\rangle$, $J \ge 1$, and let the rotational Hamiltonian be $H_{\mathrm{rot}} = B(R)(\mathbf J - \mathbf L)^2$ with $B(R) = \hbar^2/(2\mu R^2)$. Its L-uncoupling part is $-B(R)(J_+L_- + J_-L_+)$ with molecule-fixed $J_\pm$. Let $\{|n\rangle\}$ be the vibronic levels of ${}^1\Sigma^+$ and ${}^1\Sigma^-$ states with energies $E_n \ne E_{\Pi v}$, assumed remote in the sense that second-order perturbation theory applies, and set $s_n = 0$ for $\Sigma^+$ and $s_n = 1$ for $\Sigma^-$. Define

$$
q = 2\sum_n (-1)^{s_n}\frac{\left|\langle \Pi, \Lambda = +1, v|B(R)L_+|n\rangle\right|^2}{E_{\Pi v} - E_n} .
$$

Then to second order in the L-uncoupling interaction, each rotational level $J$ of the ${}^1\Pi$ state splits into two levels of opposite total parity (the $e$ and $f$ levels), and

$$
|E_e(J) - E_f(J)| = |q|\,J(J+1),
$$

the sign of $q$ determining which parity component lies higher. The $\Sigma^+$ states shift only one parity component and the $\Sigma^-$ states only the other. For a singlet state with $\Lambda \ge 1$, the lowest nonvanishing order is $2\Lambda$ and the splitting is proportional to $\prod_{k=-\Lambda}^{\Lambda-1}\left[J(J+1) - k(k+1)\right]^{1/2} = \prod_{k=0}^{\Lambda-1}\left[J(J+1) - k(k+1)\right]$, which equals $J(J+1)$ for $\Lambda=1$, equals $(J-1)J(J+1)(J+2)$ for $\Lambda=2$, and grows like $[J(J+1)]^\Lambda$.

## Context

Lambda doubling is observed in the rotational spectra of molecules such as OH, NO and CH, and its parameters measure the electronic coupling between Pi and Sigma states. Van Vleck's analysis established the perturbative origin of the effect and its characteristic $J$ dependence.

## Depends on

None.

## Proof depends on

None.

## Expansion

The parity combinations $(|\Omega = 1\rangle \pm (-1)^{J}|\Omega = -1\rangle)/\sqrt2$, with phase conventions fixed by the reflection $\sigma_v$, are eigenstates of total parity. The molecule-fixed ladder factor connecting $\Omega = 0$ and $\Omega = \pm1$ at fixed $J$ has magnitude $\sqrt{J(J+1)}$, so each $|\Omega = \pm1\rangle$ couples to a $\Sigma$ level with magnitude $\sqrt{J(J+1)}\,|\langle\Pi,+1,v|BL_+|n\rangle|$; reflection symmetry makes these two couplings add in one parity combination (amplitude multiplied by $\sqrt2$) and cancel in the other, with $\Sigma^+$ and $\Sigma^-$ selecting opposite combinations. Second-order perturbation theory then shifts one component by $2J(J+1)|\langle\Pi,+1,v|BL_+|n\rangle|^2/(E_{\Pi v} - E_n)$ and leaves the other unshifted, which summed over $n$ gives $q$. For general $\Lambda$, each L-uncoupling step changes $\Lambda$ by one with rotational factor $[J(J+1)-k(k+1)]^{1/2}$, so connecting $+\Lambda$ to $-\Lambda$ needs $2\Lambda$ steps whose rotational factors multiply to $\prod_{k=-\Lambda}^{\Lambda-1}[J(J+1)-k(k+1)]^{1/2}=\prod_{k=0}^{\Lambda-1}[J(J+1)-k(k+1)]$. Prerequisites: Hund's case (a) basis and parity eigenstates, molecule-fixed angular momentum ladder elements, the action of $\sigma_v$ on $\Sigma^\pm$ and $\Pi$ states, and degenerate perturbation theory to order $2\Lambda$.

## Sources

- J. H. Van Vleck, On sigma-Type Doubling and Electron Spin in the Spectra of Diatomic Molecules, Phys. Rev. 33, 467-506 (1929), [doi:10.1103/PhysRev.33.467](https://doi.org/10.1103/PhysRev.33.467)
