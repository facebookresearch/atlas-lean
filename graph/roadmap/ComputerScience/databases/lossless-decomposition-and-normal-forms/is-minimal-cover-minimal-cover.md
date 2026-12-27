# The minimal-cover algorithm is correct

Let $A$ be a finite set of attributes with decidable equality, $l$ a list of functional dependencies
over $A$ and $\mathit{attrs}$ a list of attributes in which every attribute of $A$ occurs. Then the
set of dependencies output by the [minimal-cover algorithm](minimal-cover.md) on $l$ and
$\mathit{attrs}$ is a minimal cover of the set of dependencies of $l$.
