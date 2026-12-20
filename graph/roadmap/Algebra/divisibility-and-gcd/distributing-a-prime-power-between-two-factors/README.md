# Distributing a prime power between two factors

Let $M$ be a commutative monoid with zero in which nonzero factors cancel. Let $p\in M$ be prime: it is nonzero, is not a unit, and whenever it divides a product it divides a factor. If $xy=ap^n$ for $x,y,a\in M$ and a natural number $n$, there are natural numbers $i,j$ and elements $b,c\in M$ such that $i+j=n$, $a=bc$, $x=bp^i$, and $y=cp^j$.

## Idea

Primality assigns one copy of $p$ at a time to one of the factors. The factors $b$ and $c$ need not be prime to $p$: the result distributes the specified $n$ copies, not every copy that might divide $xy$.

## Statements

- [Distributing a prime power between two factors](statement.md) (`mul_eq_mul_prime_pow`)
