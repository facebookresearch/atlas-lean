# A localization-preserving monad descends through a reflector

Let i:D→C and L⊣i be as above, and let (T,η_T,μ_T) be an ordinary monad on C preserving L-equivalences. Then T_hat=L T i:D→D has a natural monad structure. Its unit on Y is L(η_T,iY)∘ε_Y^(-1). Its multiplication is L(μ_T,iY)∘(L T(η_(T iY)))^(-1):L T i L T iY→L T iY. The inverse exists because T preserves the reflector-unit equivalence. This hypothesis is required; an arbitrary reflected endofunctor is not thereby a monad.

## Proof sketch

The L-equivalence-preserving endofunctors form a monoidal subcategory of End(C) under composition. F↦L F i is strong monoidal: the composition comparison is (L F(η_(G i)))^(-1):L F i L G i→L F G i, and the identity comparison is the counit Li≅id_D. Naturality of η and the triangle identities give its coherence. Transport the monoid (T,η_T,μ_T) along this strong monoidal functor. The displayed structure maps are its transported unit and multiplication, so all monad laws follow.

## Depends on

- [ordinary monad](../ordinary-monads-and-algebras/ordinary-monad.md)
- [reflector equivalence](reflector-equivalence.md)

## Proof depends on

- [reflector functor](../../adjunctions-and-kan-extensions/ordinary-reflective-categories/reflector-functor.md)
- [reflector adjunction](../../adjunctions-and-kan-extensions/ordinary-reflective-categories/reflector-adjunction.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [publisher edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem5.1(5) and proof, p.2091, strong-monoidal endofunctor descent and inverse L F η formula.
