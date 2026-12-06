# Dense range under positive operator domination

For bounded adjointable positive operators S,T on a complete Hilbert B-module, if 0≤S≤T
and S has dense range, then T has dense range.

## Proof sketch

The square root of S also has dense range. For R_epsilon=(T+epsilon I)^(-1), positive
order and CFC give ||epsilon R_epsilon S^(1/2)||²≤epsilon²||R_epsilon T
R_epsilon||≤epsilon/4. Since epsilon R_epsilon is contractive, it converges strongly to
zero on the dense range of S^(1/2) and therefore on the module. Thus T
R_epsilon=I−epsilon R_epsilon converges strongly to I, proving dense range of T.

## Depends on

- [End](../../../not-yet-classified/adjointable/end.md)

## Proof depends on

- [Continuous functional calculus for a normal element](../../cstar-algebra-structure/functional-calculus/continuous-functional-calculus.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Proposition 13.6.1 and the positive-domination step in the full proof of Theorem 13.6.2.
