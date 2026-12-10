# A Galois category is equivalent to finite continuous Aut(F)-sets

Let $\mathcal{C}$ be a Galois category (Mathlib's `CategoryTheory.GaloisCategory`: a
`PreGaloisCategory` that has a fibre functor) and $F \colon \mathcal{C} \to \mathrm{FinSet}$ a
fibre functor (`CategoryTheory.PreGaloisCategory.FiberFunctor`). Give $\operatorname{Aut}(F)$ the
topology induced by its action on the finite discrete sets $F(Y)$. Then the functor
`CategoryTheory.PreGaloisCategory.functorToContAction F`, which sends $Y$ to the finite set $F(Y)$
with its continuous action of $\operatorname{Aut}(F)$, is an equivalence from $\mathcal{C}$ to the
category of finite sets with a continuous action of $\operatorname{Aut}(F)$.
