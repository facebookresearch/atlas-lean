# A polynomial interval comparison that keeps the simplicial basepoint fixed

Let $(K,x)$ be a pointed simplicial set. Give $A=A_{\rm PL}(K)$ the augmentation $\epsilon$ at $x$, and put

$$
C_x(K)=A_{\rm PL}(K\times\Delta[1])\times_{\Omega_1}\mathbb Q,
$$

where the map to $\Omega_1$ is restriction to $x\times\Delta[1]$. Pullback along the two projections followed by multiplication induces an augmented cochain-algebra quasi-isomorphism $P_\epsilon(A)\to C_x(K)$. It commutes with both evaluations at the endpoints. There is no connectedness or finiteness hypothesis on $K$.

## Proof sketch

The multiplication map takes $a\otimes\omega$ to $\operatorname{pr}_K^*a\cdot\operatorname{pr}_{\Delta[1]}^*\omega$. Its restriction to the basepoint cylinder is $\epsilon(a)\omega$, so it restricts to the indicated pullbacks along constant forms. Evaluating at either endpoint gives the same map as evaluating the tensor factor there first.

The scalar summand of $C_x(K)$ splits off, leaving the relative form complex for $(K\times\Delta[1],x\times\Delta[1])$. Projection to $(K,x)$ and either endpoint inclusion are homotopy inverses as maps of pairs: at the lower endpoint use the pointwise minimum of the two interval coordinates, and at the upper endpoint use the maximum. Both are simplicial maps and fix the first coordinate. On relative simplicial chains the prism operator for a homotopy $H$ takes an $n$-simplex $\sigma$ to the sum of the terms $(-1)^j H(s_j\sigma,\alpha_j)$, where $\alpha_j:[n+1]\to[1]$ is zero through $j$ and one after $j$. Adjacent internal faces cancel with opposite signs; the remaining faces give the chain-homotopy equation between the endpoint maps. The terms of a simplex in the subpair remain in the subpair, so the homotopy descends to relative chains. Dualizing and using the natural relative polynomial de Rham comparison gives a quasi-isomorphism from each endpoint evaluation on $C_x(K)$ to $A$. Endpoint evaluation on $P_\epsilon(A)$ is already a quasi-isomorphism. The commuting endpoint square now gives the claimed quasi-isomorphism. Throughout this construction the restriction to $x\times\Delta[1]$ is a constant scalar form.

## Depends on

- [The augmentation-fixed polynomial path algebra](augmentation-fixed-polynomial-path.md)
- [Polynomial forms on simplicial sets](../simplex-forms/polynomial-form-functor.md)

## Proof depends on

- [Endpoint evaluation of an augmentation-fixed polynomial path](augmentation-fixed-path-endpoint-quasi-isomorphism.md)
- [The polynomial de Rham comparison for a simplicial pair](../tensor-and-comparison/relative-polynomial-de-rham.md)

## Sources

- Stephen Halperin, [*Lectures on minimal models*](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Mémoires de la SMF (N.S.) 9–10 (1983), Theorem 14.18 and Property 15.7, pp. 185–188, for the relative comparison, and Property 15.12, pp. 190–192, for the augmented basepoint-fixed cylinder. The simplicial proof above uses the interval prism on the relative pair.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Theorem 2.10 and its proof, pp. 111–113, for the prism face cancellation. Here the prism terms are given by simplicial degeneracies and the monotone interval maps $\alpha_j$.
