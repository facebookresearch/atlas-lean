# Precomposition preserves pointwise limits

Let $J,C,E,D$ be categories, with $D$ admitting limits of shape $J$, and fix $F:C\to E$. Precomposition sends a functor $H:E\to D$ to $H\circ F:C\to D$. This functor between functor categories preserves limits of shape $J$.

## Idea

Precomposition only changes the argument where a functor is evaluated. Since limits of functors can be computed separately at each argument, the limiting cone remains limiting.

## Statements

- [Precomposition preserves limits of a fixed shape](precomposition-preserves-limits-of-a-fixed-shape.md) — `CategoryTheory.whiskeringLeft_preservesLimitsOfShape`.
