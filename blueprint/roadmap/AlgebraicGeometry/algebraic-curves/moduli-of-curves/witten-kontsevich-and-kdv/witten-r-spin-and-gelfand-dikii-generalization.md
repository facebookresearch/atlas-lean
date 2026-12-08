# Faber–Shadrin–Zvonkine theorem on Witten's $r$-spin conjecture

For every integer $r \ge 2$, the generating function of Witten's $r$-spin top intersection numbers on the moduli stack $\overline{\mathcal{M}}_{g,n}^{1/r}$ of $r$-spin curves is the unique $\tau$-function of the $r$-th Gel'fand–Dikii ($r$-KdV) hierarchy satisfying the string equation.

Let $r \ge 2$. An $r$-spin structure on a marked curve $(C; p_1, \dots, p_n)$ with Ramond/Neveu–Schwarz twists $a_1, \dots, a_n \in \{0, 1, \dots, r - 2\}$ satisfying $2g - 2 - \sum_{i=1}^n a_i \equiv 0 \pmod r$ is an $r$-th root $\mathcal{L}$ of $\omega_{C,\log}(-\sum_{i=1}^n (a_i + 1) p_i)$ on an orbifold stable curve. Witten's virtual class $c_W(a_1, \dots, a_n) \in H^{2D}(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ of complex codimension $D = \frac{(r - 2)(g - 1) + \sum a_i}{r}$ (constructed algebraically by Polishchuk–Vaintrob and Chiodo) defines $r$-spin correlators

$$\langle \tau_{d_1, a_1} \cdots \tau_{d_n, a_n} \rangle_g^{1/r} := \frac{1}{r^g} \int_{\overline{\mathcal{M}}_{g,n}} c_W(a_1, \dots, a_n) \, \psi_1^{d_1} \cdots \psi_n^{d_n}.$$

**Theorem (Faber–Shadrin–Zvonkine 2010).** The partition function $Z^{(r)} = \exp(\sum_{g \ge 0} \hbar^{2g-2} F_g^{(r)})$ of Witten's $r$-spin intersection numbers is the unique $\tau$-function of the $r$-th Gel'fand–Dikii hierarchy satisfying the string equation (and the $W_r$-constraints); for $r = 2$, $c_W = 1$ and the statement reduces to the Witten–Kontsevich theorem.

## Depends on

- [The Witten–Kontsevich theorem](witten-kontsevich-theorem.md)
- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)

## Proof depends on

- [The Witten–Kontsevich theorem](witten-kontsevich-theorem.md)
- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)

## Expansion

This frontier umbrella theorem is still to be expanded into modular steps:

- construction of the moduli stack $\overline{\mathcal{M}}_{g,n}^{1/r}$ of twisted $r$-spin curves and algebraic construction of Witten's top Chern class $c_W$ satisfying the CohFT axioms (Polishchuk–Vaintrob 2001; Chiodo 2006);
- identification of the genus-$0$ $r$-spin Frobenius manifold with the Saito $A_{r-1}$ singularity Frobenius manifold (Witten 1993);
- Givental–Teleman reconstruction at a semisimple deformation point and proof of invariance of the $r$-KdV $\tau$-function property under Givental's $R$-matrix action (Faber–Shadrin–Zvonkine 2010, Theorem 1.1).

## Sources

- C. Faber, S. Shadrin, and D. Zvonkine, *Tautological relations and the $r$-spin Witten conjecture*, Ann. Sci. Éc. Norm. Supér. (4) 43 (2010), Theorem 1.1, pp. 621–658, [https://doi.org/10.24033/asens.2130](https://doi.org/10.24033/asens.2130).
- E. Witten, *Algebraic geometry associated with matrix models of two-dimensional gravity*, in *Topological Methods in Modern Mathematics*, Publish or Perish, 1993, pp. 235–269.
- A. Polishchuk and A. Vaintrob, *Algebraic construction of Witten's top Chern class*, in *Advances in Algebraic Geometry Motivated by Physics*, Contemp. Math. 276, AMS, 2001, pp. 229–249, [https://doi.org/10.1090/conm/276/04523](https://doi.org/10.1090/conm/276/04523).
