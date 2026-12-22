# The free coequalizer presentation of an algebra

For a monad $T$ with multiplication $\mu:T^2\to T$ and an algebra $a:TA\to A$, the algebra is the coequalizer in $T$-algebras of the two maps from the free algebra on $TA$ to the free algebra on $A$ with underlying maps $Ta$ and $\mu_A$. The coequalizing map has underlying arrow $a$.

## Idea

The pair encodes two ways to evaluate a nested operation: first evaluate its inputs, or first flatten the operation. The quotient identifies these evaluations.

## Statements

- [The free coequalizer presentation of an algebra](statement.md) (`CategoryTheory.Monad.beckAlgebraCoequalizer`)
