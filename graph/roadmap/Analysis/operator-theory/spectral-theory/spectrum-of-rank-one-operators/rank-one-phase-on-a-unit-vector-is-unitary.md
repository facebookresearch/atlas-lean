# For a unit vector $v$ and $|\lambda|=1$, the rank-one phase $x\mapsto x+(\lambda-1)\langle v,x\rangle v$ is unitary

Let $E$ be a complex inner product space with inner product linear in the second argument, let $v\in E$ with $\|v\|=1$, let $\lambda\in\mathbb C$ with $|\lambda|=1$, and let $Ux=x+(\lambda-1)\langle v,x\rangle v$. Then $\|Ux\|=\|x\|$ for every $x\in E$, and $U$ is a bijection of $E$ whose inverse is $x\mapsto x+(\overline\lambda-1)\langle v,x\rangle v$. So $U$ preserves inner products and is a unitary operator; it multiplies $v$ by $\lambda$ and fixes every vector orthogonal to $v$.

## Depends on

- [Positive-definite real or complex inner product](../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Proof depends on

- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): for the decomposition of $x$ into $\langle v,x\rangle v$ and an orthogonal remainder.
- [Polarization identity for a real or complex inner product](../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md): a norm-preserving linear map preserves inner products.
- Pythagoras for two orthogonal vectors (plain text).

## Expansion

- Formalize the unitarity of a rank-one phase.

## Sources

- The result is derived here.
