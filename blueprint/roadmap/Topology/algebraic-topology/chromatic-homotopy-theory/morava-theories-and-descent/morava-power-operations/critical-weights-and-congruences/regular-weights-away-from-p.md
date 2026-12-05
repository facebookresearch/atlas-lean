# Every weight other than p is regular

For the algebraic power-approximation monad, every weight m≠p is regular. Thus testing weight p suffices in the critical-weight subalgebra criterion.

## Proof sketch

Weights 0 and 1 have isomorphic units. Suppose the input is finite free. For $m\ge 2$ prime to $p$, let $i=p^r$ be the largest power of $p$ smaller than $m$. The coefficient of $t^{p^r}$ in $(1+t)^m$ modulo $p$ is the top base-$p$ digit of $m$, by factoring this polynomial over the base-$p$ digits. Thus $\binom mi$ is prime to $p$, the partition subgroup $\Sigma_i\times\Sigma_{m-i}$ contains a Sylow subgroup, and the product map splits. If $p\mid m$ and $m\ne p$, put $d=m/p>1$. The group $(\Sigma_p)^d\rtimes\Sigma_d$ acting on $d$ blocks of size $p$ has prime-to-$p$ index because $v_p((pd)!)=d+v_p(d!)=v_p((p!)^d d!)$. Its extended-power section gives the surjectivity of $T_dT_p\to T_m$. The finite-free presentation and sifted-colimit preservation give the epimorphic families on every input.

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

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 10.1 and proof, pp. 365–366 (arXiv v2 Proposition 10.2).
