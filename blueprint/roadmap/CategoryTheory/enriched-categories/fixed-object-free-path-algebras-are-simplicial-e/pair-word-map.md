# Pair Word map

Two-edge free words are natural under componentwise simplicial-quiver maps `f`:

```lean
pairWord Q x y z ≫ homMap (FreeQuiver.map f) x z =
  (f x y ⊗ₘ f y z) ≫ pairWord R x y z
```
