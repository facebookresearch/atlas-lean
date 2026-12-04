# Distributions as extensive quantities

Let $\mathcal E$ be a cartesian closed category with finite limits and
commutative ring object $R$. For any object $M$, its object of **synthetic
extensive quantities** is
$$
D'_c(M)=\operatorname{Lin}_R(R^M,R),
$$
the equalizer subobject of $(R^{R^M})$ imposing $R$-linearity.
Write $\langle T,f\rangle=T(f)$.
A map $u:M\to N$ pushes quantities forward by
$\langle u_*T,f\rangle=\langle T,f\circ u\rangle$.
Dirac evaluation is $\langle\delta_x,f\rangle=f(x)$, total is
$\langle T,1\rangle$, and multiplication by a function satisfies
$\langle gT,f\rangle=\langle T,gf\rangle$.
Pushforward is linear and preserves total.
No topology or assertion identifying these with classical Schwartz
compactly supported distributions is required for this definition.

If $R$ supports SDG differential calculus and the order-free integration
axiom (every $R\to R$ has a unique primitive vanishing at zero), then
$[a,b]$ denotes the quantity $f\mapsto F(b)-F(a)$, not a subset defined by
an order. Differential operators transpose by
$\langle L(T),f\rangle=\langle T,L(f)\rangle$; the article's derivative
convention has a plus sign, $\langle T',f\rangle=\langle T,f'\rangle$.

## Depends on

- [Commutative ring object in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/commutative-ring-object.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [The derivative of a map of the line](../../kock-lawvere-axiom/the-kock-lawvere-axiom/derivative.md)

## Proof depends on


## Sources

- A. Kock and G. E. Reyes, "Some calculus with extensive quantities: wave
  equation", *Theory and Applications of Categories* 11(14) (2003), 321–336,
  §§1–3, definition, pushforward (1), multiplication (2), derivative (3), and the order-free integration axiom. [Journal-formatted article](https://users-math.au.dk/kock/korey7.pdf).
