# Charge conjugation of the Dirac equation

The antilinear map $\psi \mapsto i\gamma^2 \overline{\psi}$ sends solutions of the Dirac equation for charge $q$ to solutions for charge $-q$ with the same mass and potential, preserves the probability density, and turns negative-energy plane waves into positive-energy ones: the mathematical model of the positron.

**Theorem.** Use units with $\hbar = c = 1$, the metric $\eta = \operatorname{diag}(1, -1, -1, -1)$ on $\mathbb R^4$ with coordinates $x^0 = t$, $x^1, x^2, x^3$, and the Dirac-representation gamma matrices $\gamma^0 = \operatorname{diag}(1, 1, -1, -1)$ and $\gamma^j = \begin{pmatrix} 0 & \sigma_j \\ -\sigma_j & 0 \end{pmatrix}$ ($j = 1, 2, 3$, with the $2 \times 2$ blocks $\sigma_j$ written out there) of the [free Dirac Hamiltonian](energy-spectrum-of-the-free-dirac-hamiltonian.md). They are unitary, $\gamma^0, \gamma^1, \gamma^3$ have real entries and $\gamma^2$ has purely imaginary entries; parts 1 and 2 use only the anticommutation relations and these entry patterns, while part 3 also uses that $\gamma^2$ is unitary. Let $m \ge 0$, $q \in \mathbb R$, let $A_0, \dots, A_3 : \mathbb R^4 \to \mathbb R$ be continuous, and for $\psi \in C^1(\mathbb R^4, \mathbb C^4)$ put

$$
\mathcal D_{q, A}\, \psi = i \gamma^\mu (\partial_\mu + i q A_\mu)\, \psi - m \psi, \qquad \psi^c = i \gamma^2\, \overline{\psi},
$$

with summation over $\mu$ and $\overline{\psi}$ the componentwise complex conjugate. Then:

1. $\gamma^2\, \overline{\gamma^\mu} = -\gamma^\mu \gamma^2$ for $\mu = 0, 1, 2, 3$;
2. $\mathcal D_{-q, A}\, \psi^c = i\gamma^2\, \overline{\mathcal D_{q, A}\, \psi}$; in particular $\mathcal D_{q, A}\psi = 0$ if and only if $\mathcal D_{-q, A}\psi^c = 0$;
3. $(\psi^c)^c = \psi$, $(z\psi)^c = \overline z\, \psi^c$ for $z \in \mathbb C$, and $|\psi^c|^2 = |\psi|^2$ pointwise;
4. if $A = 0$, $\psi = u\, e^{-i(Et - p \cdot x)}$ with $u \in \mathbb C^4 \setminus \{0\}$ and $E < 0$, and $\mathcal D_{q, 0}\psi = 0$, which holds exactly when $E = -\sqrt{|p|^2 + m^2}$ and $u$ lies in the negative-energy eigenspace of the [free Dirac Hamiltonian](energy-spectrum-of-the-free-dirac-hamiltonian.md) $H(p)$, then $\psi^c = (i\gamma^2 \overline u)\, e^{-i(|E| t - (-p) \cdot x)}$ satisfies $\mathcal D_{-q, 0}\psi^c = 0$: it is a solution of energy $|E| > 0$ and momentum $-p$.

So a negative-energy solution of charge $q$ is, after conjugation, a positive-energy solution of the same mass and opposite charge, which is how the hole theory's vacancies acquire charge $-q$. That such particles exist is an experimental fact, not part of the model.

## Depends on

- [Energy spectrum of the free Dirac Hamiltonian](energy-spectrum-of-the-free-dirac-hamiltonian.md): the negative-energy eigenspace of $H(p)$, used to state part 4

## Proof depends on

- [Energy spectrum of the free Dirac Hamiltonian](energy-spectrum-of-the-free-dirac-hamiltonian.md): its fixed matrices give the reality and unitarity identities in parts 1–3, and its eigenspaces identify the energy in part 4.

## Expansion

For $\mu \ne 2$ the matrix $\gamma^\mu$ is real and anticommutes with $\gamma^2$; for $\mu = 2$, $\overline{\gamma^2} = -\gamma^2$. This is part 1. Conjugating $\mathcal D_{q,A}\psi$ uses that $m$, $q$ and $A_\mu$ are real: $\overline{\mathcal D_{q,A}\psi} = -i\,\overline{\gamma^\mu}(\partial_\mu - iqA_\mu)\overline\psi - m\overline\psi$, and multiplying on the left by $i\gamma^2$ and applying part 1 gives $\mathcal D_{-q,A}\,\psi^c$. For part 3, $(\psi^c)^c = i\gamma^2\, \overline{i\gamma^2}\, \psi = \gamma^2 \overline{\gamma^2}\,\psi = -(\gamma^2)^2 \psi = \psi$, and $\gamma^2$ is unitary. In part 4, multiplying $\mathcal D_{q,0}\psi = 0$ by $\gamma^0$ turns it into $H(p)u = Eu$ with $H(p) = \sum_j p_j \gamma^0\gamma^j + m\gamma^0$, and $\mathcal D_{-q,0}\psi^c = 0$ follows from part 2; the rest is the computation of the conjugate exponential. In Physlib at the linked revision, the explicit matrices are `γ0_eq_matrix`, …, `γ3_eq_matrix` in [`Physlib/Relativity/CliffordAlgebra.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/CliffordAlgebra.lean).

## Sources

For the sign and phase convention, [*Relativistic Quantum Mechanics*, NPTEL, Lecture 13, opening charge-conjugation derivation](http://elearn.psgcas.ac.in/nptel/courses/video/115108074/lec13.pdf), gives $\psi^c=i\gamma^2\psi^*$ in the Dirac basis and the equation with the opposite charge. The star on the spinor in that formula means componentwise conjugation.

Support (read for this page):

- "Charge conjugation", *Wikipedia*, revision 1383767316, section "Charge conjugation for Dirac fields" ([permanent link](https://en.wikipedia.org/w/index.php?title=Charge_conjugation&oldid=1383767316)): $\psi^c = \eta_c C (\psi^\dagger\gamma^0)^{\mathsf T}$ solves the Dirac equation with the sign of the charge reversed.

Attribution (originals were not consulted; cited for attribution only):

- P. A. M. Dirac, "The quantum theory of the electron", *Proceedings of the Royal Society of London A* 117 (1928), 610–624, [doi:10.1098/rspa.1928.0023](https://doi.org/10.1098/rspa.1928.0023)
- P. A. M. Dirac, "A theory of electrons and protons", *Proceedings of the Royal Society of London A* 126 (1930), 360–365, [doi:10.1098/rspa.1930.0013](https://doi.org/10.1098/rspa.1930.0013)
- E. Majorana, "Teoria simmetrica dell'elettrone e del positrone", *Il Nuovo Cimento* 14 (1937), 171–184, [doi:10.1007/BF02961314](https://doi.org/10.1007/BF02961314)

Scope: the support's companion article, "Plane-wave solutions to the Dirac equation" (revision 1354534173, section "Charge conjugation"), gives $C = i\gamma^2\gamma^0$ in the Dirac representation and the exchange of positive- and negative-energy spinors, from which $C(\psi^\dagger\gamma^0)^{\mathsf T} = i\gamma^2\psi^*$ follows because $\gamma^0$ is real and diagonal (this page writes $\overline\psi$ for the componentwise conjugate $\psi^*$); the explicit form $i\gamma^2\overline\psi$ in the Dirac representation, parts 1 to 4, is a proposed specialization of the support's conjugation, checked here against Physlib's explicit matrices and unverified against the original texts.
