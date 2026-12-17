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

- Prove that the class $W(a_1,\dots,a_n)=r^{-g}c_W(a_1,\dots,a_n)$ on $\overline{\mathcal{M}}_{g,n}$ vanishes whenever $a_i=r-1$ for some $i$ (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, property 1, p. 26, citing A. Polishchuk, *Witten's top Chern class on the moduli space of higher spin curves*, in *Frobenius Manifolds*, Aspects Math. E36, Vieweg, 2004, 253–264).
- Prove that for the forgetful map $p:\overline{\mathcal{M}}_{g,n+1}\to\overline{\mathcal{M}}_{g,n}$, $p^*W(a_1,\dots,a_n)=W(a_1,\dots,a_n,0)$ (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, property 2, p. 26, citing A. Polishchuk, *Witten's top Chern class on the moduli space of higher spin curves*, in *Frobenius Manifolds*, Aspects Math. E36, Vieweg, 2004, 253–264).
- Prove that for the gluing maps $q:\overline{\mathcal{M}}_{g_1,n_1+1}\times\overline{\mathcal{M}}_{g_2,n_2+1}\to\overline{\mathcal{M}}_{g,n}$ and $\rho:\overline{\mathcal{M}}_{g-1,n+2}\to\overline{\mathcal{M}}_{g,n}$, $q^*W(a_1,\dots,a_n)=\sum_{a'+a''=r-2}W(a_1,\dots,a_{n_1},a')\times W(a'',a_{n_1+1},\dots,a_n)$ and $\rho^*W(a_1,\dots,a_n)=\sum_{a'+a''=r-2}W(a_1,\dots,a_n,a',a'')$ (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, property 3, p. 26, citing A. Polishchuk, *Witten's top Chern class on the moduli space of higher spin curves*, in *Frobenius Manifolds*, Aspects Math. E36, Vieweg, 2004, 253–264).
- Prove that the genus-$0$ part of $F^{[r]}=\sum_{g\ge0}\sum_{n\ge1}\sum_{d,a}\langle\tau_{d_1,a_1}\cdots\tau_{d_n,a_n}\rangle_g^{1/r}\,t^{a_1}_{d_1}\cdots t^{a_n}_{d_n}/n!$ satisfies the string, dilaton and topological recursion equations (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, p. 26, citing T. J. Jarvis, T. Kimura and A. Vaintrob, *Moduli spaces of higher spin curves and integrable hierarchies*, Compos. Math. 126 (2001), 157–212).
- Prove that the string, dilaton and topological recursion equations express every genus-$0$ correlator of $F^{[r]}$ through the correlators with $n = 3$ and $n = 4$ (stated without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, p. 27).
- Prove that an element of Givental's group sends the product $Z^{\mathrm{pt}}\times\dots\times Z^{\mathrm{pt}}$ of $r-1$ copies of the Gromov–Witten potential of a point to a series $Z^{(r)}=\exp\sum_g\hbar^{g-1}F^{(r)}_g$ such that $Z^{(r)}|_{\hbar=1}$ is the $\tau$-function of the string solution of the $r$-th Gel'fand–Dikii hierarchy and $F^{(r)}=\sum_g F^{(r)}_g$ is that string solution (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, p. 27, citing A. Givental, *$A_{n-1}$ singularities and nKdV hierarchies*, Mosc. Math. J. 3 (2003), 475–505).
- Prove that the genus-$0$ parts of $F^{(r)}$ and $F^{[r]}$ coincide (stated without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, p. 27).
- Prove that $\deg c_W(a_1,\dots,a_n)=\frac{(r-2)(g-1)+\sum_i a_i}{r}$ (Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, p. 27).
- Prove that $F^{[r]}$ is homogeneous for the weight function $w(i)=\frac{i}{r}-1$ and dimension $\frac{r-2}{r}$ (Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, p. 27).
- Prove that the genus-$0$ quantum product of $F^{[r]}$ at $(t_{0,1},\dots,t_{0,r-2})$ is isomorphic, after a bipolynomial change of coordinates $(t_{0,1},\dots,t_{0,r-2})\mapsto(s_1,\dots,s_{r-2})$, to $\mathbb{C}[X]/(X^{r-1}+s_1X^{r-3}+\dots+s_{r-2})$ (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, pp. 27–28, citing A. Givental, *$A_{n-1}$ singularities and nKdV hierarchies*, Mosc. Math. J. 3 (2003), 475–505).
- Prove that $\mathbb{C}[X]/(X^{r-1}+s_1X^{r-3}+\dots+s_{r-2})$ is semisimple wherever this polynomial has $r-1$ distinct roots (Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, p. 28).
- Prove that the homogeneous genus expansion of $F^{(r)}_0$ is regular at the origin (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.1, p. 28, citing A. Givental, *$A_{n-1}$ singularities and nKdV hierarchies*, Mosc. Math. J. 3 (2003), 475–505).
- Prove that a linear combination $L$ of dual graphs is produced by Y.-P. Lee's algorithm if and only if the intersection numbers of $[L]$ with all tautological classes of complementary dimension vanish (Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 1.1, Theorem 1, p. 4, proved in Section 3.2, pp. 24–25).
- Prove that a linear combination $L$ of dual graphs is a universal relation whenever its induced vector for the point vanishes and $\tau_k(L)$ is a universal relation for every $k\ge1$ (Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 2.4.2, Theorem 4, p. 20, proved in Section 5, pp. 31–42).
- Prove that a power series $F=\sum_g\hbar^{g-1}F_g$ that is homogeneous, vanishes on every tautological relation, has $F_0$ semisimple at some point, has every correlator expressible through genus-$0$ correlators by homogeneity and tautological relations alone, and has the homogeneous genus expansion of $F_0$ regular at the origin coincides with that homogeneous genus expansion (Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 2.3, Theorem 3, p. 18).
- Prove that every double ramification cycle on $\overline{\mathcal{M}}_{g,n}$ is a tautological class (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.2, proof of Theorem 5, p. 30, citing C. Faber and R. Pandharipande, *Relative maps and tautological classes*, J. Eur. Math. Soc. 7 (2005), 13–49).
- Prove that a monomial in $\psi$- and $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$ of degree at least $g$ for $g\ge1$, or at least $1$ for $g=0$, is a linear combination of push-forwards $q_*[(\mathrm{DR})_1\times\dots\times(\mathrm{DR})_k]$ of products of double ramification cycles along gluing maps to boundary strata (used without proof in Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.2, proof of Theorem 5, p. 30, citing E.-N. Ionel, *Topological recursive relations in $H^{2g}(\overline{\mathcal{M}}_{g,n})$*, Invent. Math. 148 (2002), 627–658).
- Prove that $\int_{\overline{\mathcal{M}}_{g,n}}\beta\,W(a_1,\dots,a_n)$ vanishes unless the class $\beta$ has complex degree at least $g$ (Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.2, proof of Theorem 5, pp. 30–31).
- Prove that every correlator $\langle\tau_{d_1,a_1}\cdots\tau_{d_n,a_n}\rangle_g^{1/r}$ can be expressed through genus-$0$ correlators using only tautological relations (Faber, Shadrin and Zvonkine, 2009, arXiv:math/0612510v3, Section 4.2, Theorem 5, p. 29, proved on pp. 30–31).

## Sources

- C. Faber, S. Shadrin, and D. Zvonkine, *Tautological relations and the $r$-spin Witten conjecture*, Ann. Sci. Éc. Norm. Supér. (4) 43 (2010), Theorem 1.1, pp. 621–658, [https://doi.org/10.24033/asens.2130](https://doi.org/10.24033/asens.2130).
- E. Witten, *Algebraic geometry associated with matrix models of two-dimensional gravity*, in *Topological Methods in Modern Mathematics*, Publish or Perish, 1993, pp. 235–269.
- A. Polishchuk and A. Vaintrob, *Algebraic construction of Witten's top Chern class*, in *Advances in Algebraic Geometry Motivated by Physics*, Contemp. Math. 276, AMS, 2001, pp. 229–249, [https://doi.org/10.1090/conm/276/04523](https://doi.org/10.1090/conm/276/04523).
- arXiv:math/0612510v3 (2009), read; published as Ann. Sci. Éc. Norm. Supér. (4) 43 (2010), 621–658.
