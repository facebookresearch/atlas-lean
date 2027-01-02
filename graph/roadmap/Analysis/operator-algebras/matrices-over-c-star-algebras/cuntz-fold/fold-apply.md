# Fold apply

Let `R` be a semiring. Let `ι` be a finite index type with decidable equality. The star on `R`
is an involution reversing products. `S` acts on `R` compatibly with multiplication on both sides.
For `v : ι → R` and `X : CStarMatrix ι ι R`. Assume `∀ i j : ι, star (v i) * v j = if i = j then 1
else 0` and `(∑ i : ι, v i * star (v i)) = 1`. The fold evaluates to its ordered double sum. A
monoid acting additively on a star semiring is a special case.
