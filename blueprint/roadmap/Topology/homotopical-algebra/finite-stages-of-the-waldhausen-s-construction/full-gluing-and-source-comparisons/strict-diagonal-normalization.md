# Zero-object diagonals can be normalized to the chosen zero

Let $\mathcal C$ be a small category with cofibrations and a chosen zero
object $0$. For every zero-object diagonal stage $A\in S_n^z(\mathcal C)$
there are a chosen-zero stage $NA\in S_n^{\mathrm{str}}(\mathcal C)$ and
an isomorphism of diagrams $\varepsilon_A:NA\cong A$, with identity components off the diagonal and the unique zero-object
isomorphism on each diagonal entry.

## Proof sketch

Set $(NA)_{ii}=0$ and $(NA)_{ij}=A_{ij}$ for $i<j$. For an arrow
$u:x\to y$ of $\operatorname{Ar}[n]$, put
$(NA)(u)=\varepsilon_{A,y}^{-1}A(u)\varepsilon_{A,x}$. Cancellation proves
the functor laws and naturality of $\varepsilon_A$. Under these component
isomorphisms the cofiber square for $NA$ becomes the cofiber square for $A$.
The pushout property transfers by the universal property, and cofibrations
are closed under composition with isomorphisms. This applies also when a
pair of indices coincides. Thus $NA$ satisfies the chosen-zero condition.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The interval category](../../../not-yet-classified/stable-infinity-sconstruction/interval-category.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)

## Proof depends on

- [Stage invariance under natural isomorphism](../../../../CategoryTheory/not-yet-classified/of-nat-iso.md)
- [The square through the diagonal is a pushout](../is-pushout-actual-square.md)

## Sources

- F. Waldhausen, *Algebraic K-theory of spaces*, LNM 1126, Springer (1985), 318–419 — [Cof 1 and Cof 3, p. 320; §1.3, p. 328, chosen-zero stages and their cofiber squares](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, *The K-book*, GSM 145, AMS (2013) — [II Definition 9.1, cofibrations and the pushout definition of cofiber; IV Definition 8.3, chosen-zero convention](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- T. Leinster, *Basic Category Theory*, Cambridge University Press (2014) — [§1.3, natural isomorphisms and equivalences; §5.2, colimits and their universal property](https://doi.org/10.1017/CBO9781107360068).
