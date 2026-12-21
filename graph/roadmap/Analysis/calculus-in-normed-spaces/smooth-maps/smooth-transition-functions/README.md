# Smooth transition functions

Put $h(t)=0$ for $t≤0$ and $h(t)=\exp(-1/t)$ for $t>0$. The real transition function is $x↦h(x)/(h(x)+h(1-x))$.

## Idea

For $x≤0$ only the denominator has a nonzero term; for $x≥1$ the numerator equals the denominator. Between the two plateaux both terms are positive.

## Statements

- [A cutoff that rises from zero to one](a-cutoff-that-rises-from-zero-to-one.md) (`Real.smoothTransition`)
