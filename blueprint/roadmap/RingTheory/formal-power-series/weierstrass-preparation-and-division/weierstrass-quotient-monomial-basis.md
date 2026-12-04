# The monomial basis of a Weierstrass quotient

Let $A$ be a commutative local ring complete and separated for its maximal-ideal adic topology. Let $g\in A[[x]]$ have nonzero residue of finite order $d$. Then $A[[x]]/(g)$ is a free $A$-module of rank $d$, with basis the classes of $1,x,\ldots,x^{d-1}$. For $d=0$ the quotient is zero and the basis is empty.

## Proof sketch

Preparation supplies a distinguished monic polynomial $f$ and a unit $h$ with $g=fh$. The degree comparison gives $\operatorname{natDegree}(f)=d$. The quotient algebra isomorphism, induced by polynomial inclusion, identifies $A[x]/(f)$ with $A[[x]]/(g)$. Transport the monic polynomial quotient's power basis through this isomorphism. Since the class of $x$ maps to the class of $x$, the transported basis is exactly the displayed sequence of monomials.

## Depends on

- [weierstrass factorization at an ideal](weierstrass-factorization-at-an-ideal.md)
- [local weierstrass factorization data](local-weierstrass-factorization-data.md)

## Proof depends on

- [weierstrass preparation existence](weierstrass-preparation-existence.md)
- [weierstrass polynomial degree](weierstrass-polynomial-degree.md)
- [weierstrass polynomial quotient equivalence](weierstrass-polynomial-quotient-equivalence.md)
- [adjoin root](../../ideals-and-constructions/adjoin-root-constructions/adjoin-root.md)
- [monic polynomial quotient power basis](../../ideals-and-constructions/adjoin-root-constructions/monic-polynomial-quotient-power-basis.md)

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean), exists_isWeierstrassFactorization, lines808–814; local degree comparison lines718–725; quotient equivalence lines832–835.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean), AdjoinRoot.powerBasis', lines737–750, full ring-general basis.
