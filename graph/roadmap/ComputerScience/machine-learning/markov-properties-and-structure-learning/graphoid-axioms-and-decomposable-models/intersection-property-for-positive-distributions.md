# Intersection property of conditional independence for positive distributions

For strictly positive discrete laws, conditional independence obeys the intersection rule: two conditional independences of $X$ from $Y$ and from $W$, each given the other variable and $Z$, combine into independence of $X$ from the pair $(Y,W)$ given $Z$.

**Theorem (intersection property).** Let $X,Y,Z,W$ be random variables with values in finite sets $\mathcal X,\mathcal Y,\mathcal Z,\mathcal W$ whose joint probability mass function $p$ satisfies $p(x,y,z,w)>0$ for every $(x,y,z,w)$. If $X\perp\!\!\!\perp Y\mid(Z,W)$ and $X\perp\!\!\!\perp W\mid(Z,Y)$, then

$$
X\perp\!\!\!\perp(Y,W)\mid Z .
$$

Together with symmetry, decomposition, weak union and contraction, this makes the conditional independence relation of a positive law a graphoid. Positivity cannot be dropped: if $Y=W=X$ is a fair bit and $Z$ is constant, both hypotheses hold while $X$ and $(Y,W)$ are dependent.

## Expansion

The proof writes both hypotheses as factorizations $p(x,y,z,w)=f(x,z,w)g(y,z,w)=h(x,z,y)k(w,z,y)$ and uses positivity to divide, showing that $p(x\mid y,z,w)$ does not depend on $(y,w)$. A formal treatment needs conditional independence for finite positive weights in factorization form, the semigraphoid rules already available, and the fair-bit counterexample for the non-positive case. A good expansion states the factorization criterion for conditional independence of a positive weight as its own lemma and derives the intersection rule from it.

## Depends on

- [Conditional independence for a finite weight](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional independence is symmetric](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/symm.md)
- [Decomposition](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-decomp.md)
- [Weak union](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-weak-union.md)

## Proof depends on

- [Conditional independence for a finite weight](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional independence is symmetric](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/symm.md)
- [Decomposition](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-decomp.md)
- [Weak union](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/semigraphoid-lemmas-for-finite-conditional-indep/cond-indep-weak-union.md)
- [The factorization criterion for conditional independence](../../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep-of-depends-on.md)

## Sources

- A. P. Dawid, *Conditional independence in statistical theory*, Journal of the Royal Statistical Society Series B 41(1):1-31, 1979. Section 4 (axioms of conditional independence and the positivity condition). <https://doi.org/10.1111/j.2517-6161.1979.tb01052.x>
- S. L. Lauritzen, *Graphical Models*, Oxford Statistical Science Series 17, Clarendon Press, Oxford, 1996. Section 3.1, property (C5) and Proposition 3.1. <https://doi.org/10.1093/oso/9780198522195.001.0001>
