# Line bundles extend across a regular boundary

Let $X$ be a smooth integral quasi-projective variety over a characteristic-zero field and let $U\subset X$ be a dense open subscheme. Every line bundle on $U$ extends to a line bundle on $X$.

## Proof sketch

The regular local rings on $X$ and $U$ are UFDs, so on each scheme the map from the Picard group to the Weil divisor class group is an isomorphism. Represent the line bundle on $U$ by a finite Weil divisor, and take the closure in $X$ of each of its prime divisors with the same coefficient. Each closure still has codimension one, since its generic point lies in the open $U$. This gives a Weil divisor on $X$ restricting to the chosen divisor on $U$. The invertible sheaf of that divisor restricts to the given line bundle.

## Sources

- The Stacks Project, [More Algebra, pinned regular local UFD lemma](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/more-algebra.tex#L36800-L36803), Tag 0AG0.
- The Stacks Project, [Divisors, pinned Picard-to-class-group isomorphism](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/divisors.tex#L6907-L6931), Tag 0BE9; [Weil divisor class of a rational section](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/divisors.tex#L6807-L6825).
