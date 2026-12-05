# The second tangent bundle

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object and $M$
an object.
The **second tangent bundle** of $M$ is $T(TM)=(M^D)^D$. Identify an element $\hat\tau:D\to M^D$ with
the map $\tau:D\times D\to M$, $\tau(d_1,d_2)=\hat\tau(d_2)(d_1)$, so that $T(TM)\cong M^{D\times D}$.
Under this identification the bundle projection $\pi_{TM}:T(TM)\to TM$ is $\tau\mapsto\tau(-,0)$, the
restriction to the first axis, and the tangent map $T(\pi_M)=\pi_M^D:T(TM)\to TM$ is
$\tau\mapsto\tau(0,-)$, the restriction to the second axis.

## Depends on

- [Tangent bundle M^D](../tangent-bundles/tangent-bundle.md)
- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.7, Definition 7.1 and the functoriality of $T$, and Exercise 7.1 ($T(TM)\cong M^{D\times D}$). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
