# The derivative of a map of the line

Let $\mathcal E$ be cartesian closed with finite limits, and let $R$ be a commutative ring
object satisfying the Kock–Lawvere axiom. For a subobject $U\hookrightarrow R$ invariant under
addition of $D$, and a morphism $f:U\to R$, its **derivative** is the unique morphism
$f':U\to R$ satisfying

$$
f(x+d)=f(x)+d\,f'(x)\qquad(x\in U,\ d\in D).
$$

The invariance assumption means that $U\times D\to R$, $(x,d)\mapsto x+d$, factors through
$U$. Write $\tau_U:U\to U^D$ for its transpose and $\gamma:R^D\to R$ for slope formation.
Then $f'=\gamma\circ f^D\circ\tau_U$. In particular, $U=R$ gives the derivative of every
morphism $R\to R$, and the construction may be iterated.

The construction is uniform in the function and its parameters: there is a morphism
$R^U\times U\to R$, $(f,x)\mapsto f'(x)$ with the displayed characterization. The categorical
construction needs no invertibility assumption on $2$.

For an arbitrary subobject $U\hookrightarrow R$, the derivative is defined on the subobject
$U_D$ of points $x$ for which $x+D$ factors through $U$. Precisely, $U_D$ is the pullback of
$U^D\hookrightarrow R^D$ along $\tau_R:R\to R^D$. It maps to $U$ by evaluation at $0_D$.
For $U\hookrightarrow R^n$, the $i$th partial derivative is defined in the same way on the
pullback along $x\mapsto[d\mapsto x+d e_i]$, and is characterized there by

$$
f(x+d e_i)=f(x)+d\,\partial_i f(x).
$$

Membership and the displayed identities are interpreted through generalized elements at every
parameter object, not just global points.

## Depends on

- [The Kock–Lawvere axiom](kock-lawvere-axiom.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.2, Theorem 2.1 and the paragraphs following it; §I.4,
  (4.4) and the definition of partial derivatives; §II.5, (5.5)–(5.7), for the categorical,
  parameterized construction without the additional standing assumption of §I.2.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
