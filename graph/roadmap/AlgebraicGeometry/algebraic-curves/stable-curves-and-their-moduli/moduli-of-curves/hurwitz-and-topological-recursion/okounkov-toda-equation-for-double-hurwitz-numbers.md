# Okounkov's 2D Toda hierarchy theorem for double Hurwitz numbers

Okounkov's theorem proves that the generating function of disconnected double Hurwitz numbers in two sets of power-sum variables $\mathbf{p}, \mathbf{q}$ is a $\tau$-function of the 2D Toda lattice hierarchy (and in particular a KP $\tau$-function in each variable set separately).

Define the disconnected double Hurwitz generating function with degree parameter $Q$, branch-point parameter $u$, and two sequences of rescaled variables $t_k = p_k / k$, $s_k = q_k / k$ ($k \ge 1$):

$$\tau_{\mathrm{DH}}(\mathbf{t}, \mathbf{s}; u, Q) := \sum_{d \ge 0} Q^d \sum_{r \ge 0} \frac{u^r}{r!} \sum_{\mu, \nu \vdash d} H^\bullet_r(\mu, \nu) \, p_\mu q_\nu = \sum_{\lambda} Q^{|\lambda|} e^{u f_2(\lambda)} s_\lambda(\mathbf{t}) s_\lambda(\mathbf{s}).$$

**Theorem (Okounkov 2000).** Under the boson–fermion correspondence on the charge-$0$ infinite wedge space $\Lambda^{\frac{\infty}{2}}_0 V$, the series $\tau_{\mathrm{DH}}(\mathbf{t}, \mathbf{s}; u, Q)$ equals the vacuum expectation value

$$\tau_{\mathrm{DH}}(\mathbf{t}, \mathbf{s}; u, Q) = \langle 0 | e^{\sum_{k \ge 1} t_k \alpha_k} \, Q^{H} e^{u \mathcal{F}_2} \, e^{\sum_{k \ge 1} s_k \alpha_{-k}} | 0 \rangle,$$

where $\mathcal{F}_2 = \sum_{k \in \mathbb{Z} + \frac{1}{2}} \frac{k^2}{2} {:}\psi_k \psi^*_k{:}$ is the diagonal quadratic fermion operator with eigenvalue $f_2(\lambda)$ on $|\lambda\rangle$. Because $Q^H e^{u \mathcal{F}_2}$ lies in the group $\widehat{\mathrm{GL}}_\infty$, $\tau_{\mathrm{DH}}$ is a $\tau$-function of the 2D Toda lattice hierarchy (and specializing $s_k = \delta_{k,1}$ shows that the simple Hurwitz generating function $H^\bullet(u; \mathbf{p})$ is a KP $\tau$-function).

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Burnside–Frobenius character formula for simple and double Hurwitz numbers](burnside-frobenius-character-formula-for-hurwitz-numbers.md)

## Proof depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Burnside–Frobenius character formula for simple and double Hurwitz numbers](burnside-frobenius-character-formula-for-hurwitz-numbers.md)
- [Goulden–Jackson cut-and-join operator and PDE for Hurwitz numbers](goulden-jackson-cut-and-join-equation.md)

## Expansion

This node is still to be expanded into modular steps:

- construction of the semi-infinite wedge Fock space $\Lambda^{\frac{\infty}{2}} V$, fermionic operators $\psi_k, \psi_k^*$, bosonic oscillators $\alpha_k$, and the Frobenius characteristic isomorphism identifying $|\lambda\rangle$ with the Schur function $s_\lambda$ (Okounkov 2000, §2);
- verification that $\mathcal{F}_2 |\lambda\rangle = f_2(\lambda) |\lambda\rangle$ and derivation of the vacuum-expectation representation from the Burnside–Frobenius formula (Okounkov 2000, Proposition 1);
- Ueno–Takasaki bilinear characterization of 2D Toda $\tau$-functions from $\widehat{\mathrm{GL}}_\infty$ matrix elements (Okounkov 2000, Theorem 1).

## Sources

- A. Okounkov, *Toda equations for Hurwitz numbers*, Math. Res. Lett. 7 (2000), Theorem 1, pp. 447–453, [https://doi.org/10.4310/MRL.2000.v7.n4.a10](https://doi.org/10.4310/MRL.2000.v7.n4.a10).
- M. Kazarian, *KP hierarchy for Hodge integrals*, Adv. Math. 221 (2009), §2, pp. 1–21, [https://doi.org/10.1016/j.aim.2008.10.017](https://doi.org/10.1016/j.aim.2008.10.017).
