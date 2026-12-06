# Transfer quotients vanish outside p-power weights

If $m\ge 1$ is not a power of $p$, the transfer ideal $I_m$ is the whole ring $E^0B\Sigma_m$, and the simultaneous kernel of the corresponding completed homology transfers is zero.

## Proof sketch

Write $m=\sum_j m_jp^j$ and choose a position $j$ with $m_j\ne 0$ and $p^j<m$. In $\mathbb F_p[X]$, the coefficient of $X^{p^j}$ in $(1+X)^m=\prod_s(1+X^{p^s})^{m_s}$ is $m_j$: all lower positions together have degree at most $p^j-1$. Thus the partition subgroup for $i=p^j$ has index $\binom mi$ prime to $p$ and contains a Sylow $p$-subgroup up to conjugacy. The prime-to-$p$ transfer splitting gives a split epimorphism in cohomology and a split monomorphism for its dual completed homology transfer. This one subgroup suffices for both assertions.

## Depends on

- [The symmetric-group cohomology transfer quotient](symmetric-group-transfer-quotient.md)
- [Completed extended powers of Morava E-modules](../e-modules-and-completion/completed-e-extended-power.md)

## Proof depends on

- [The Sylow-subgroup extended-power retract](../localized-extended-powers/sylow-extended-power-retract.md)
- [Localized extended powers preserve finite-free modules](../localized-extended-powers/localized-extended-powers-finite-free.md)
- [Finite-free module duality and retract closure](../module-completion-and-freeness/finite-free-module-duality-and-retracts.md)

## Sources

- N. P. Strickland, [*Morava E-theory of symmetric groups*](https://doi.org/10.1016/S0040-9383(97)00054-2), Topology 37(4) (1998), 757–779; [arXiv:math/9801125v1](https://arxiv.org/abs/math/9801125), Lemma 8.10, printed p. 12.
- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §6.2 (p. 355); arXiv:0902.2499v2, §6.2.
