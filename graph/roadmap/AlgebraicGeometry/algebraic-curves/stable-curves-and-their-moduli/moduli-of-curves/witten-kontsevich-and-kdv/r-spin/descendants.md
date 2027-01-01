# Normalized $r$-spin descendants and their partition function

Fix an integer $r\ge 2$. For $g\ge 0$, $n\ge 1$, $2g-2+n>0$, let $a_i\in\{0,\ldots,r-2\}$ and $d_i\in\mathbb Z_{\ge 0}$. Write $\psi_i$ for the cotangent class at the $i$-th marking on $\overline{\mathcal M}_{g,n}$. Use the notation $C_{g,\mathbf a}:=r\,p_*c_W^{\mathrm{spin}}$ on this stack, with $p$ forgetting the root. Thus $r^{-g}C_{g,\mathbf a}$ denotes the normalized Witten class $W^r_{g,n}(v_{a_1},\ldots,v_{a_n})$, not a further rescaling of it.

Define the closed $r$-spin correlators by

$$
\left\langle\prod_{i=1}^n\tau_{d_i,a_i}\right\rangle_g^{1/r}
:=\frac{1}{r^g}\int_{\overline{\mathcal M}_{g,n}} C_{g,\mathbf a}\prod_{i=1}^n\psi_i^{d_i}.
$$

Use zero for inadmissible twists ($r\nmid 2g-2-\sum_i a_i$) or for a degree other than the top degree, i.e. unless $\sum_i d_i+((r-2)(g-1)+\sum_i a_i)/r=3g-3+n$.

For commuting formal variables $t_d^a$ and genus parameter $\hbar$, define

$$
F_g^{(r)}(t):=\sum_{\substack{n\ge 1\\2g-2+n>0}}\frac{1}{n!}
\sum_{\mathbf a,\mathbf d}\left\langle\prod_{i=1}^n\tau_{d_i,a_i}\right\rangle_g^{1/r}
\prod_{i=1}^n t_{d_i}^{a_i},
\qquad Z^{(r)}:=\exp\!\left(\sum_{g\ge 0}\hbar^{2g-2} F_g^{(r)}\right).
$$

The inner sum runs over ordered tuples in the ranges above. There are no unmarked terms in the exponent.

## Depends on

- [Witten's class and the $r$-spin cohomological field theory](witten-class.md)
- [Cotangent line classes](../../tautological-ring/psi-classes-on-mbar-gn.md)
- [Descendant potentials of a cohomological field theory](../../cohfts-and-frobenius-manifolds/ancestors-descendants-and-givental-quantization.md)

## Proof depends on

- [Witten's class and the $r$-spin cohomological field theory](witten-class.md)
- [Dimension of the moduli stack](../../stable-curves-and-deligne-mumford/deformation-theory-and-virtual-dimension-of-mbar-gn.md)

## Sources

- [C. Faber, S. Shadrin and D. Zvonkine, *Tautological relations and the $r$-spin Witten conjecture* (arXiv:math/0612510v3, §1.2, p. 5, normalization; §4.1, pp. 26–27, series and dimension condition)][faber2010tautological].
- [T. J. Jarvis, T. Kimura and A. Vaintrob, *Moduli spaces of higher spin curves and integrable hierarchies* (arXiv:math/9905034v4, §3.3, (32)–(34), normalization on the spin stack)][jarvis2001higher].
- [A. Buryak, E. Clader and R. J. Tessler, *Closed extended $r$-spin theory and the Gelfand–Dickey wave function* (arXiv:1710.04829v3, §1, p. 1; Remark 2.1; §4.2, pp. 13–14, closed theory with $\varepsilon=\hbar$)][buryak2019closed].

[faber2010tautological]: https://arxiv.org/abs/math/0612510v3
[jarvis2001higher]: https://arxiv.org/abs/math/9905034v4
[buryak2019closed]: https://arxiv.org/abs/1710.04829v3
