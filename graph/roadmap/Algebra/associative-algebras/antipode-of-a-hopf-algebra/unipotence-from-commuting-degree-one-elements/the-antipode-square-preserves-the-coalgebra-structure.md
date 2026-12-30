# The antipode square preserves the coalgebra structure

Let $H$ be a Hopf algebra over a commutative ring $k$ with identity. Write $S$ for the antipode, $\Delta:H\to H\otimes_k H$ for the coproduct and $\varepsilon:H\to k$ for the counit. The composite $S^2=S\circ S$ is a coalgebra endomorphism: for every $x\in H$,

$$
\Delta(S^2(x))=(S^2\otimes S^2)(\Delta(x)),\qquad
\varepsilon(S^2(x))=\varepsilon(x).
$$

## Depends on

- [Commutative ring with identity](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Hopf algebra over a commutative semiring](hopf-algebra.md)
- [Linear map](../../../modules/linear-map.md)

## Proof depends on

- [Comultiplication of the antipode](../comultiplication-of-the-antipode/comul-antipode.md)
- The counit identity $\varepsilon\circ S=\varepsilon$.

## Sources

- D. Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://arxiv.org/pdf/2109.02101v3), *Communications in Mathematics* **31** (2023), no. 1, Lemma 2.12(a), p. 311 (not read; unverified).
