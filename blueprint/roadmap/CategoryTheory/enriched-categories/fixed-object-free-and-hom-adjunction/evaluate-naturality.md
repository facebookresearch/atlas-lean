# Evaluate naturality

Path evaluation is natural in every fixed-label enriched map `f : C ⟶ D`:

```lean
FreeQuiver.map
  (Q := quiver ((underlyingFunctor.{u} (O := O)).obj C))
  (R := quiver ((underlyingFunctor.{u} (O := O)).obj D))
  (fun x y => homMap f x y) ≫ evaluate D = evaluate C ≫ f
```
