# A cube cylinder retracts onto its bottom and boundary sides

For n≥0, put C_n=[−1,1]^n and $T_n=(C_n×\{0\})∪(∂C_n×[0,1])$. Let $m(x)=max(\{0\}∪\{|x_i|:i<n\})$ and λ(x,t)=2/max(2−t,2m(x)). Then r(x,t)=(λ(x,t)x,2+λ(x,t)(t−2)) is a continuous retraction C_n×[0,1]→T_n. For n=0 the boundary is empty and the formula sends the interval to its initial point.

## Proof sketch

The denominator lies in [1,2], so λ is continuous and 1≤λ≤2/(2−t). If m(x)>0, also λ≤1/m(x). Thus each output spatial coordinate lies in [−1,1], and the output height lies between0 andt. When the maximum in the denominator is 2−t the height is0; when it is2m(x), a spatial coordinate has absolute value1. Hence the image lies in T_n. If t=0 or m(x)=1, the denominator is2 and λ=1, so r fixes T_n. These algebraic checks include m=0 and n=0.

## Depends on

- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Proposition4.48, pp379–380, proof of the product-chart lifting step uses a retraction onto the bottom and boundary sides; the displayed radial formula is explicitly derived and checked here.
