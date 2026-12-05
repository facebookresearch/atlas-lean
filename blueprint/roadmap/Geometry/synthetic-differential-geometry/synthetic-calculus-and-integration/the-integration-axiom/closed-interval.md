# Closed intervals of the line

Let $\mathcal E$ be a topos and let $R$ be a commutative ring object with a preorder $\leq$
compatible with its ring structure. For elements $a$ and $b$ of $R$, the **closed interval** is

$$
[a,b]=\{x\in R\mid a\leq x\wedge x\leq b\}.
$$

The end points cannot be recovered from the interval: $[a,b]=[a,b+d]$ for every nilpotent $d$.
Every interval is stable under addition of first-order infinitesimals, $x\in[a,b]\wedge d\in
D\Rightarrow x+d\in[a,b]$, so that the derivative of a map $g:[a,b]\to R$ is defined on all of
$[a,b]$ under the Kock–Lawvere axiom; and every interval is convex:
$x,y\in[a,b]\wedge0\leq t\leq1\Rightarrow x+t\cdot(y-x)\in[a,b]$.

## Depends on

- [A preorder on the line](preorder-on-the-line.md)
- [The object D of first-order infinitesimals](../../kock-lawvere-axiom/the-kock-lawvere-axiom/first-order-infinitesimals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.13, the definition of intervals after (13.2) and the properties stated there.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
