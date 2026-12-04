# Function objects as internal modules

In a cartesian closed category, let $R$ be an internal ring, $W$ an internal
$R$-module, and $X$ an object. The object $W^X$ has pointwise module operations.
On a parameter family $f:T\times X\to W$, addition and scalar multiplication are
$(f+g)(t,x)=f(t,x)+g(t,x)$ and $(rf)(t,x)=r(t)f(t,x)$.
If $R$ is commutative, the regular-module function object $R^X$ is an
internal commutative $R$-algebra under pointwise multiplication.
No smoothness, order or integration assumption is needed.

## Depends on

- [Module Obj](module-obj.md)
- [Monoidal closed category](../monoidal-closed-category.md)
- [Commutative ring object in a cartesian monoidal category](../commutative-ring-object.md)

## Proof depends on


## Sources

- A. Kock and G. E. Reyes, “Some calculus with extensive quantities: wave equation”,
  *Theory and Applications of Categories* 11(14) (2003), 321–336, §§1–2, intensive function objects and their pointwise operations.
  [Published article](https://users-math.au.dk/kock/korey7.pdf).
