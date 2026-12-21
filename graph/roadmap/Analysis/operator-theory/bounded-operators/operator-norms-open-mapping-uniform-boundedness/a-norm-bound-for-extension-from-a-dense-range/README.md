# A norm bound for extension from a dense range

Let $E,G$ be normed spaces over a nontrivially normed field $K$, let $F$ be a Banach space over another such field, and let $T:E→F$ be continuous semilinear for an isometric scalar homomorphism. Suppose $e:E→G$ is continuous linear with dense range and there is a nonnegative real $N$ such that $‖x‖≤N‖e(x)‖$ for all $x$. The extension of $T$ along $e$ has operator norm at most $N‖T‖$.

## Idea

The lower bound on $e$ turns control of $T(x)$ into control in the norm of the dense image. Completeness of the target lets the bound survive passage to limits.

## Statements

- [Controlling an extended semilinear operator](controlling-an-extended-semilinear-operator.md) (`ContinuousLinearMap.opNorm_extend_le`)
