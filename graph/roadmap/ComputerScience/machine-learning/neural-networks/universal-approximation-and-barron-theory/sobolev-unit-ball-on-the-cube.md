# Sobolev unit ball for uniform approximation on the cube

Let $d,n$ be positive integers and $Q=[0,1]^d$. For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_d)$ of nonnegative integers, write $|\alpha|=\sum_{j=1}^d\alpha_j$. Write $D^\alpha f$ for the corresponding weak partial derivative on the interior of $Q$, with $D^0 f=f$.

The space $W^{n,\infty}(Q)$ requires a real function and its weak derivatives through order $n$ to be essentially bounded. Its closed unit ball here is

$$
F_{n,d}=\left\{f\in W^{n,\infty}(Q):
\max_{|\alpha|\le n}\operatorname*{ess\,sup}_{x\in Q}|D^\alpha f(x)|\le 1\right\},
$$

where essential suprema use Lebesgue measure. For pointwise values use the $C^{n-1}(Q)$ representative with Lipschitz derivatives of order $n-1$, taking derivatives through order $n-1$ at the boundary by continuity.

## Depends on

- [Multi-indices of order at most `k`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/multi-indices.md)
- [Weak derivative of order `m` on a set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [`L^p` norm of a weak derivative](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/weak-deriv-norm.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), read as [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §3.2, definition of the Sobolev class and unit ball before Theorem 1, p. 9.
