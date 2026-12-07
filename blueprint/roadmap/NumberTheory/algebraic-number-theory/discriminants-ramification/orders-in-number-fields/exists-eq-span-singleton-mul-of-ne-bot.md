# Every class of an order contains an ideal coprime to a given ideal

Let $O$ be an order
in a number field $K$ (`NumberField.IsOrder`), let $\mathfrak{n} \neq 0$ be an ideal of $O$, and
let $I$ be an invertible fractional ideal of $O$ (a unit of `FractionalIdeal O⁰ K`). Then there
are $x \in K$, $x \neq 0$, and an ideal $\mathfrak{b}$ of $O$ with
$\mathfrak{b} + \mathfrak{n} = O$ and $I = x\mathfrak{b}$.

This is K. Conrad, *The conductor ideal of an order*, Theorem 5.2(1) (p. 14): "For each nonzero
ideal n in O, every ideal class in Cl(O) has a representative that is an ideal in O and is
relatively prime to n." The proof is Conrad's: with $\mathfrak{a}$ an integral ideal in the class
of $I^{-1}$ and $\mathfrak{p}_1, \dots, \mathfrak{p}_r$ the maximal ideals containing
$\mathfrak{n}$, take $x \in \mathfrak{a}$ outside every $\mathfrak{p}_i\mathfrak{a}$ and
$\mathfrak{b} = x\mathfrak{a}^{-1}$; Conrad's Chinese remainder step is replaced by an induction
on $r$. The instance `IsFractionRing O K` (which follows from `hO`,
`NumberField.IsOrder.isFractionRing`) is assumed so that $x\mathfrak{b}$ can be written with
`FractionalIdeal.spanSingleton`.
