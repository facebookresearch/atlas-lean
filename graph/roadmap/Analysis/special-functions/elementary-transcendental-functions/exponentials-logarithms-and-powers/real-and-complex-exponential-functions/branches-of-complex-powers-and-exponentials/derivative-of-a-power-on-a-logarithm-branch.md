# Derivative of a power on a logarithm branch

Let $U\subseteq\mathbb C\setminus\{0\}$ be a region with a logarithm branch $L$. For a fixed $a\in\mathbb C$ set $P_a(z)=\exp(aL(z))$ on $U$. Then at every $z\in U$,

$$
P_a'(z)=aP_{a-1}(z)=a\exp((a-1)L(z)).
$$

Both powers use the same branch, which need not be the principal one.

## Depends on

- [Branch of the complex logarithm](../../the-principal-logarithm-of-a-product/branch-of-the-complex-logarithm.md)
- [Values of a multivalued complex power](values-of-a-multivalued-complex-power.md): $L$ selects one value at each base $z$.
- [Complex exponential in real coordinates](../complex-exponential-in-real-coordinates.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): use the complex derivative.

## Proof depends on

- [Derivative of a logarithm branch](../../the-principal-logarithm-of-a-product/derivative-of-a-logarithm-branch.md): $L'(z)=1/z$.
- [The complex exponential is holomorphic and equal to its own derivative](../complex-exponential-derivative.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): differentiating $\exp(aL(z))$ gives $a\exp(aL(z))/z$.
- [Addition law for the complex exponential](../addition-law-for-the-complex-exponential.md): split $aL(z)=(a-1)L(z)+L(z)$ and use $\exp(L(z))=z$.

## Sources

- Jeremy Orloff, [*Complex Variables with Applications*, Topic 2: Analytic Functions](https://ocw.mit.edu/courses/18-04-complex-variables-with-applications-spring-2018/330e301bd727c7bdaa679cf44cb75fe3_MIT18_04S18_topic2.pdf), MIT OpenCourseWare, 18.04, Spring 2018, §2.9, items 10–11, pp. 14–15, especially item 11 on p. 15 for the power rule with any choice of logarithm branch.
- Mathlib, [`HasDerivAt.const_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L343-L346), for the derivative of a constant multiple.
