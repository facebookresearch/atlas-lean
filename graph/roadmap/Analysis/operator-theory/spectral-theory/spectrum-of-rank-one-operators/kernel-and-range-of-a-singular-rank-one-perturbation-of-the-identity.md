# The singular rank-one perturbation $x\mapsto x+\alpha\langle w,x\rangle v$ of the identity with $1+\alpha\langle w,v\rangle=0$ has kernel $\mathbb Kv$ and range $w^\perp$

Let $E$ be an inner product space over $\mathbb K=\mathbb R$ or $\mathbb C$ with inner product linear in the second argument, let $v,w\in E$, $\alpha\in\mathbb K$, and $Tx=x+\alpha\langle w,x\rangle v$. Suppose $1+\alpha\langle w,v\rangle=0$. Then $\alpha\ne0$, $v\ne0$ and $w\ne0$; the kernel of $T$ is the line $\mathbb Kv$, and the range of $T$ is $w^\perp=\{y\in E:\langle w,y\rangle=0\}$, a closed subspace of codimension one. (When $1+\alpha\langle w,v\rangle\ne0$, $T$ is invertible: see the related page below.)

## Depends on

- [Positive-definite real or complex inner product](../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): continuity of $y\mapsto\langle w,y\rangle$, so $w^\perp$ is closed.
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): with the unit vector $w/\|w\|$, for $E=w^\perp\oplus\mathbb Kw$ and codimension one.
- The identity $\langle w,Tx\rangle=(1+\alpha\langle w,v\rangle)\langle w,x\rangle$ (plain text).

## Related topics

- [The spectrum of $x \mapsto f(x)\,y$ lies in $\{0, f(y)\}$](not-mem-spectrum-smul-right.md): with $\mu=1$, $f=\langle w,\cdot\rangle$ and $y=-\alpha v$, the explicit inverse in the nonsingular case.
- [Resolvent of a self-adjoint operator after a rank-one perturbation](resolvent-of-a-self-adjoint-rank-one-perturbation.md)

## Expansion

- Formalize the kernel and range of a singular rank-one perturbation of the identity.

## Sources

- The result is derived here.
