# The solution set criterion for a right adjoint

Fix a universe w. Let D have w-small hom sets up to equivalence and all w-small limits. Suppose G:D → C preserves those limits. If, for each object A of C, there is a w-small family of arrows A → G(Bᵢ) such that every arrow A → G(X) factors through one of them via G applied to a map Bᵢ → X, then G is a right adjoint.

## Idea

The test bounds the possible ways of mapping an object into the image of the functor. The solution set gives a weakly initial family in the structured-arrow category. The limit hypotheses turn that family into the initial object needed for a universal arrow.

## Statements

- [The solution set criterion for a right adjoint](statement.md) — `CategoryTheory.isRightAdjoint_of_preservesLimits_of_solutionSetCondition`.
