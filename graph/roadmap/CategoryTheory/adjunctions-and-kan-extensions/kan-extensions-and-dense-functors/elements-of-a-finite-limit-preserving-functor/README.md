# Elements of a finite-limit-preserving functor

Let $C$ have finite limits and let $F:C\to\mathrm{Type}_w$ be a functor into types in universe $w$ that preserves finite limits. The category of elements has objects $(c,x)$ with $x\in F(c)$ and arrows $(c,x)\to(d,y)$ given by $u:c\to d$ with $F(u)(x)=y$. It is cofiltered: it is nonempty, each pair of objects has a common predecessor, and each parallel pair becomes equal after precomposition with some arrow.

## Idea

The terminal object supplies an element, products refine any two elements to a common predecessor, and equalizers let one refine parallel arrows until they agree.

## Statements

- [Elements of a finite-limit-preserving functor](statement.md) — `CategoryTheory.Functor.isCofiltered_elements`.
