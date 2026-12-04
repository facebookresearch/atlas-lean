# Étaleness notions and open inclusions

Let $\mathcal E$ be a topos. An **étaleness notion** (in the sense of Joyal) is a class $\mathcal R$ of
maps of $\mathcal E$ that (i) contains the isomorphisms and is closed under composition; (ii) is stable
under pullback; (iii) descends along epimorphisms: in a pullback of $u$ along an epimorphism $g$, if
the pulled-back map is in $\mathcal R$ then so is $u$; (iv) contains both factors of the epi–mono
factorization of each of its maps; (v) contains $g$ whenever $g\circ p\in\mathcal R$, $p\in\mathcal R$
and $p$ is epic; (vi) contains the coproduct injections, and contains $f:\sum A_i\to B$ whenever it
contains every $f\circ\mathrm{incl}_i$; and (vii) contains the diagonal $A\to A\times_BA$ of each of
its maps $A\to B$. Its monic members are the **open inclusions**, and a subobject is **open** if its
inclusion is an open inclusion.

## Depends on

- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.19, the stability properties (i)–(vii) of Joyal's abstract étaleness notions and the open inclusions. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §9.6, the properties (i)–(iii) of étaleness notions and open inclusions as the monic étale maps. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
