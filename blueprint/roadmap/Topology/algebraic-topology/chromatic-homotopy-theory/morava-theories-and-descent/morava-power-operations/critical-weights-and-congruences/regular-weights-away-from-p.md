# Every weight other than p is regular

For the algebraic power-approximation monad, every weight m≠p is regular. Thus testing weight p suffices in the critical-weight subalgebra criterion.

## Proof sketch

Weights 0, 1 have isomorphic units. On finite-free input and m prime to p, choose the largest p-power $i<m$; the binomial coefficient(m choose i) is prime to p, so the partition subgroup Sigma_i×Sigma_(m−i) contains a Sylow subgroup and the product map splits. If p divides m≠p, put $d=m/p>1$. The group (Sigma_p)^d⋊Sigma_d acting on d blocks of size $p$ has prime-to-p index: v_p((pd)!)=d+v_p(d!)=v_p((p!)^d d!). Its extended-power section makes T_dT_p→T_m surjective. The finite-free presentation and sifted-colimit preservation give the epimorphic families for every input. The explicit block action avoids reversing wreath-product conventions.

## Depends on

- [Regular and critical weights of a monad](regular-and-critical-weight.md)

## Proof depends on

- [The Sylow-subgroup extended-power retract](../localized-extended-powers/sylow-extended-power-retract.md)
- [Wreath-product substitution of extended powers](../localized-extended-powers/extended-power-wreath-substitution.md)
- [The weight approximation preserves filtered colimits and reflexive coequalizers](../algebraic-approximation/weight-approximation-sifted-colimits.md)
- [Finite-free module homotopy is an equivalence](../module-completion-and-freeness/finite-free-module-homotopy-equivalence.md)
- [Localized extended powers preserve finite-free modules](../localized-extended-powers/localized-extended-powers-finite-free.md)
- [Finite-free module duality and retract closure](../module-completion-and-freeness/finite-free-module-duality-and-retracts.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 10.1 and proof, pp.365–366 (arXiv v2 Proposition 10.2).
