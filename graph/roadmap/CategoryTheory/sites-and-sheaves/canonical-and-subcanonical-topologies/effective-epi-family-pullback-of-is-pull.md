# Canonical and subcanonical topologies

Let `J` be a subcanonical topology on `C : Type u` with `[Category.{v} C]` and
`[HasSheafify J (Type (max u v w))]`. For `I : Type k` with
`[Small.{max u v w} I]`, an effective family `p i : U i ⟶ X`, and `f : Y ⟶ X`,
any supplied `Q i`, `a i : Q i ⟶ U i`, `q i : Q i ⟶ Y` satisfying
`IsPullback (a i) (q i) (p i) f` form an effective family `q`.
No site pullbacks or fixed choice of the `Q i` is required.
