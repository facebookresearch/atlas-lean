# GKP stabilizer commutation and logical Pauli algebra

For integer $n \ge 2$ and lattice spacing $\alpha > 0$, the GKP displacement stabilizers $S_q = e^{2\pi i \hat{q} / \alpha}$ and $S_p = e^{-i n \alpha \hat{p}}$ commute exactly, commute with the logical displacements $\bar{Z} = e^{2\pi i \hat{q} / (n\alpha)}$ and $\bar{X} = e^{-i \alpha \hat{p}}$, and satisfy the generalized Pauli braiding relation $\bar{X}\bar{Z} = e^{-2\pi i / n}\bar{Z}\bar{X}$.

Let $n \ge 2$ be an integer and $\alpha > 0$ a real lattice parameter. Define the unitary displacement operators on $L^2(\mathbb{R})$:

$$
S_q = e^{2\pi i \hat{q} / \alpha}, \qquad S_p = e^{-i n \alpha \hat{p}}, \qquad \bar{Z} = e^{2\pi i \hat{q} / (n\alpha)}, \qquad \bar{X} = e^{-i \alpha \hat{p}}.
$$

(Gottesman–Kitaev–Preskill 2001, Section IV, equations (21)–(24))

**(1) Exact stabilizer commutativity.** $S_q$ and $S_p$ commute identically: $S_p S_q = S_q S_p$. Moreover, $S_q = \bar{Z}^n$ and $S_p = \bar{X}^n$.

**(2) Logical operator centralizer and Weyl–Heisenberg braiding.** Both $\bar{X}$ and $\bar{Z}$ commute with both stabilizers ($[\bar{X}, S_q] = [\bar{X}, S_p] = [\bar{Z}, S_q] = [\bar{Z}, S_p] = 0$), and they obey the $n$-dimensional generalized Pauli relation

$$
\bar{X}\, \bar{Z} = e^{-2\pi i / n}\, \bar{Z}\, \bar{X}.
$$

In particular, for a qubit ($n = 2$), $\bar{X}\bar{Z} = -\bar{Z}\bar{X}$; choosing the square-lattice spacing $\alpha = \sqrt{\pi}$ gives $S_q = e^{2i\sqrt{\pi}\hat{q}}$, $S_p = e^{-2i\sqrt{\pi}\hat{p}}$, $\bar{Z} = e^{i\sqrt{\pi}\hat{q}}$, and $\bar{X} = e^{-i\sqrt{\pi}\hat{p}}$. The Fourier gate, for $n = 2$ the Hadamard gate, acts on the logical Pauli operators by conjugation as $\bar{X} \to \bar{Z}$, $\bar{Z} \to \bar{X}^{-1}$, and for these $q$–$p$ symmetric generators it is realized by the symplectic transformation $\hat{q} \to \hat{p}$, $\hat{p} \to -\hat{q}$ (Section IX, equations (101), (103) and (104)).

## Expansion

Derived here; no cited source states it. Under $\hat{q} \to \hat{p}$, $\hat{p} \to -\hat{q}$ the operators above map as $\bar{X} = e^{-i\sqrt{\pi}\hat{p}} \mapsto e^{i\sqrt{\pi}\hat{q}} = \bar{Z}$, $\bar{Z} \mapsto e^{i\sqrt{\pi}\hat{p}} = \bar{X}^{-1}$, $S_p \mapsto S_q$ and $S_q \mapsto e^{2i\sqrt{\pi}\hat{p}} = S_p^{-1}$, so on $L^2(\mathbb{R})$ the transformation interchanges neither $\bar{X}$ and $\bar{Z}$ nor $S_q$ and $S_p$. On the code space, where $S_p = \bar{X}^2$ acts as the identity, $\bar{X}^{-1}$ and $\bar{X}$ agree, so there the Hadamard gate interchanges the logical operators $\bar{X}$ and $\bar{Z}$.

## Depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)

## Proof depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)

## Sources

- D. Gottesman, A. Kitaev and J. Preskill, *Encoding a qubit in an oscillator*, Phys. Rev. A 64 (2001), 012310, Section IV, equations (21)–(24), and Section IX, equations (101), (103) and (104), as read in arXiv:quant-ph/0008040v3 (ar5iv HTML rendering). <https://doi.org/10.1103/PhysRevA.64.012310>
