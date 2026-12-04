# The integration axiom for entire functions

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object of $\mathcal E$ satisfying the
Kock–Lawvere axiom, so that every map $f:R\to R$ has a derivative $f':R\to R$. An
**anti-derivative** of $f$ is a map $F:R\to R$ with $F'=f$. The **integration axiom for entire
functions** says: every map $f:R\to R$ has an anti-derivative, and any two anti-derivatives of $f$
differ by a unique constant.

Under this axiom, for $f:R\to R$ and $a,b\in R$ one defines the **scalar integral**
$\int_a^bf:=F(b)-F(a)$ for any anti-derivative $F$ of $f$; it does not depend on the choice of $F$.
No preorder on $R$ is involved, and $\int_a^bf=-\int_b^af$.

## Depends on

- [The derivative of a map of the line](../../kock-lawvere-axiom/the-kock-lawvere-axiom/derivative.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.3, the Integration Axiom and the definition of scalar integrals
  $\int_a^bf$ following it. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf)
