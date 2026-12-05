# Indexed category

Let $\mathcal S$ be a category. An **$\mathcal S$-indexed category** $\mathcal C$ is a
pseudofunctor $\mathcal S^{\mathrm{op}}\to\mathbf{Cat}$: it supplies a category
$\mathcal C_A$ for each $A\in\mathcal S$, a reindexing functor
$f^*:\mathcal C_B\to\mathcal C_A$ for each $f:A\to B$, and natural isomorphisms

$$
u_A:1_{\mathcal C_A}\longrightarrow(1_A)^*,\qquad
\alpha_{f,g}:f^*g^*\longrightarrow(gf)^*.
$$

They obey the unit and associativity coherence laws. Explicitly, suppressing associators
of functor composition,

$$
\alpha_{1_A,f}\circ(u_A f^*)=1_{f^*},\qquad
\alpha_{f,1_B}\circ(f^*u_B)=1_{f^*},
$$

and for composable $f,g,h$,

$$
\alpha_{gf,h}\circ(\alpha_{f,g}h^*)=
\alpha_{f,hg}\circ(f^*\alpha_{g,h}).
$$

Reindexing is contravariant. No pullbacks, finite limits or topos structure on $\mathcal S$
are part of this definition, and the coherence isomorphisms are not required to be identities.

## Depends on

- [Category](../../categories-and-functors/category.md)
- [Pseudofunctor](../../higher-categories/development-route/pseudofunctors-transformations.md)
- [Functor](../../categories-and-functors/functor.md)
- [Natural transformation](../../categories-and-functors/natural-transformation.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Definition 1.4.4(i), pp. 50–51. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
- K. Ponto and M. Shulman, *Duality and traces for indexed monoidal categories*, TAC 26
  (2012), 582–659, Definition 2.1. [Paper](https://tac.mta.ca/tac/volumes/26/23/26-23.pdf).
