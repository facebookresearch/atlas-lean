# Applying a scalar function on the spectrum

Let $A$ be a unital star ring equipped with a topology and an algebra over a commutative semiring $R$ with an involution, a metric, continuous addition and multiplication, and continuous involution. Suppose $A$ has a continuous functional calculus over $R$ for a predicate $P$. For $f:R→R$ and $a∈A$, the calculus is zero if $P(a)$ fails or $f$ is not continuous on the spectrum of $a$. Otherwise it applies the calculus homomorphism for $a$ to the restriction of $f$ to that spectrum. Here $P$ is a condition on elements of $A$, and the spectrum of $a$ is the set of $r\in R$ for which the element $r1_A-a$ is not invertible in $A$.

Source: Mathlib, [`cfc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean#L307 "cfc").
