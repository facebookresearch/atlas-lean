# Yarotsky's deep ReLU approximation of Sobolev functions

For any positive integers $d,n$ there is a constant $c=c(d,n)>0$ with the following property. Given $0<\varepsilon<1$, one feedforward ReLU architecture with $d$ inputs and an affine scalar output suffices for the entire closed unit ball $F_{n,d}$ of $W^{n,\infty}([0,1]^d)$.

Specifically, for each $f\in F_{n,d}$ the weights can be chosen so that the resulting output $R_f$ satisfies

$$
\max_{x\in[0,1]^d}|f(x)-R_f(x)|\le\varepsilon.
$$

The architecture may connect nonconsecutive layers. Its depth $L$ counts the input and output layers. The computation unit count $U$ includes every hidden unit and the output unit, and the weight count $W$ counts all connections and one bias per computation unit. These satisfy

$$
L\le c\bigl(1+\ln(1/\varepsilon)\bigr),\qquad
\max\{W,U\}\le c\,\varepsilon^{-d/n}\bigl(1+\ln(1/\varepsilon)\bigr).
$$

## Depends on

- [Yarotsky's feedforward ReLU architectures](yarotsky-relu-architecture.md)
- [Sobolev unit ball for uniform approximation on the cube](sobolev-unit-ball-on-the-cube.md)

## Proof depends on

- [Partition of unity and overlap of the grid cutoffs](grid-partition-of-unity-on-the-cube.md)
- [Uniform error of the grid-weighted Taylor approximation](local-taylor-approximation-on-the-cube.md)
- [Chained ReLU approximation of localized monomials](relu-approximation-of-localized-monomials.md)

## Sources

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*, [Neural Networks 94 (2017), 103–114](https://doi.org/10.1016/j.neunet.2017.07.002), read as [arXiv:1610.01145v3](https://arxiv.org/abs/1610.01145v3), §2, pp. 4–5, §3, definition of error, p. 7, and §3.2, Theorem 1, p. 9, with the network count on p. 13.
