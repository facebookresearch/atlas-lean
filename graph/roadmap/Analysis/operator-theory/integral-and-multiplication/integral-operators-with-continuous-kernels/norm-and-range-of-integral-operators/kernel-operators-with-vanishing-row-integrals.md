# Norm convergence to zero from vanishing absolute row integrals

Let $k_n:[0,1]^2\to\mathbb R$ be continuous and let $K_n$ be the integral operator with kernel $k_n$ on $C([0,1],\mathbb R)$ with the supremum norm. If

$$
 \max_{x\in[0,1]}\int_0^1 |k_n(x,y)|\,dy\longrightarrow 0,
$$

then $K_n$ tends to zero in operator norm. In particular this holds for $k_n(x,y)=xy^n$.

## Depends on

- [Continuous functions on the unit interval](../kernel-space.md)
- [Continuous kernels on the unit square](../kernel-type.md)
- [Integral operator with a continuous kernel](../kernel-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Operator norm as the maximum absolute row integral](operator-norm-as-a-maximum-row-integral.md)
- [Derivatives and integrals of power laws](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): integrate the power in the stated example.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=20), §5.5, Definition 5.39 and Example 5.40, (5.14)–(5.15), printed p. 109.
