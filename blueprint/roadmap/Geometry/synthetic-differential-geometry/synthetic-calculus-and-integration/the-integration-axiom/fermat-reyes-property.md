# The Fermat–Reyes axiom

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object. **Fermat's axiom**, also
called the Fermat–Reyes axiom, says: for every map $f:R\to R$ there is a unique map
$g:R\times R\to R$ such that

$$
f(x)-f(y)=(x-y)\cdot g(x,y)\qquad\text{for all }x,y\in R.
$$

Given it, one defines the derivative $f':R\to R$ by $f'(x):=g(x,x)$. The axiom is an alternative
synthetic foundation for calculus that does not use nilpotent elements; it is due mainly to Reyes.

## Depends on

- [Commutative ring object in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.2, Exercise 2.1, the axiom (2.4) ("Fermat's Axiom"), the definition of $f'$ and
  the remarks after it; §I.13, Exercises 13.1–13.3, for its relation to the Kock–Lawvere and
  integration axioms. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §VII.2.3 ("The Fermat Axiom"), (1) and the
  definition $f'(x)=g(x,x)$ that follows it.
