# Monads on a category

A monad on $C$ is an endofunctor $T$, a natural unit $\eta:1_C\to T$ and a natural multiplication $\mu:T^2\to T$. Here $1_C$ is the identity functor and $T^2=T\circ T$. At an object $X$, flattening three layers using $T\mu_X$ or $\mu_{TX}$ and then $\mu_X$ gives the same map. Both $\mu_X\circ T\eta_X$ and $\mu_X\circ\eta_{TX}$ equal the identity of $TX$.

## Idea

For the list monad, multiplication concatenates a list of lists. Associativity says that flattening a three-level list needs no choice of parentheses.

## Statements

- [Monads on a category](statement.md) (`CategoryTheory.Monad`)
