# Paths of functions with square integrable derivatives of all orders

Let $I\subseteq\mathbb R$ be an interval and $k\ge1$. A **Sobolev-smooth path** on $I$ is a function $v\colon\mathbb R^3\times I\to\mathbb R^k$ such that for every $t\in I$ the function $v(\cdot,t)$ is smooth and all its derivatives $D_x^mv(\cdot,t)$, $m\ge0$, are in $L^2(\mathbb R^3)$, and such that for every $m\ge0$ the map $I\to L^2(\mathbb R^3)$, $t\mapsto D_x^mv(\cdot,t)$, is continuous.

For such a path:

1. for every $m\ge0$, the function $\sup_x|D_x^mv(x,t)|$ is finite and depends continuously on $t\in I$, and $D_x^mv$ is continuous on $\mathbb R^3\times I$;
2. if $u$ is a real valued Sobolev-smooth path on $I$, then $uv$ is a Sobolev-smooth path. In particular, for a path $v$ of vector fields on $\mathbb R^3$, $D_xv\,v$ is a Sobolev-smooth path.

## Depends on

None.

## Proof depends on

- [Embedding of $H^s(\mathbb R^n)$ into $C_\infty^k(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/embedding-into-classical-functions-vanishing-at-infinity.md), for $n=3$, $s=2$ and $k=0$
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Expansion

A good expansion states the two assertions separately from the definition.

## Sources

- The notion is defined here, and the two assertions are derived here.
