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

In particular, for a qubit ($n = 2$), $\bar{X}\bar{Z} = -\bar{Z}\bar{X}$; choosing the square-lattice spacing $\alpha = \sqrt{\pi}$ gives $S_q = e^{2i\sqrt{\pi}\hat{q}}$, $S_p = e^{-2i\sqrt{\pi}\hat{p}}$, $\bar{Z} = e^{i\sqrt{\pi}\hat{q}}$, and $\bar{X} = e^{-i\sqrt{\pi}\hat{p}}$, symmetrically interchanged by the Fourier transform (logical Hadamard).

## Proof sketch

Apply the Weyl commutation identity $e^{-i u \hat{p}} e^{i v \hat{q}} = e^{-i u v} e^{i v \hat{q}} e^{-i u \hat{p}}$ directly to each pair:
- For $(S_p, S_q)$, $u = n\alpha$ and $v = 2\pi / \alpha$, so $u v = 2\pi n \in 2\pi \mathbb{Z}$ and $e^{-i u v} = 1$.
- For $(\bar{X}, S_q)$, $u = \alpha$ and $v = 2\pi / \alpha$, so $u v = 2\pi$ and $e^{-i u v} = 1$.
- For $(S_p, \bar{Z})$, $u = n\alpha$ and $v = 2\pi / (n\alpha)$, so $u v = 2\pi$ and $e^{-i u v} = 1$.
- For $(\bar{X}, \bar{Z})$, $u = \alpha$ and $v = 2\pi / (n\alpha)$, so $u v = 2\pi / n$, yielding $\bar{X}\bar{Z} = e^{-2\pi i / n} \bar{Z}\bar{X}$.

## Depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)

## Proof depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)

## Sources

- D. Gottesman, A. Kitaev and J. Preskill, *Encoding a qubit in an oscillator*, Phys. Rev. A 64 (2001), 012310, Section IV, equations (21)–(24). <https://doi.org/10.1103/PhysRevA.64.012310>
