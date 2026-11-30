# Cohomological Serre spectral sequence

For a Serre fibration $F\to E\xrightarrow{p}B$ over a path connected CW base with nonempty fibre and with coefficients in a commutative ring $R$, the first-quadrant cohomological spectral sequence has

$$
E_2^{s,t}=H^s(B;\mathcal H^t(F;R))\quad\Longrightarrow\quad H^{s+t}(E;R),
\qquad
d_r\colon E_r^{s,t}\longrightarrow E_r^{s+r,t-r+1}.
$$

The coefficient system $\mathcal H^t(F;R)$ uses the contravariance of fibre cohomology. The abutment is described by a decreasing filtration: $E_\infty^{s,n-s}\cong F^sH^n(E;R)/F^{s+1}H^n(E;R)$. In this filtration $F^sH^n(E;R)=\ker(H^n(E;R)\to H^n(p^{-1}(B^{(s-1)});R))$. Its base edge is induced by $p^*$ when the fibre is path connected. The other edge comes from restricting a cohomology class to a fibre; its image lies in the monodromy invariants, the group $H^0(B;\mathcal H^t(F;R))$. The classes that can be restricted from the total space are the ones that survive the outgoing differentials from that edge.

The cohomological sequence is built from cohomology of the filtered space, with its own coefficient action and extension problems. In particular, over a general ring it cannot be obtained merely by taking the algebraic dual of every group in the homological sequence.

## Depends on

- [Relative singular cohomology](../homology-and-cohomology/relative-cohomology.md)
- [Cohomology with local coefficients](../homology-and-cohomology/cohomology-with-local-coefficients.md)
- [CW complexes](../homotopy-and-cw-complexes/cw-complex.md)
- [Serre fibrations](../homotopy-and-cw-complexes/serre-fibration.md)
- [Singular cohomology](../singular-cohomology-coefficients.md): relative cohomology gives the exact sequences of the skeletal pairs and restriction defines the fibre edge.
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md): the inverse path action on cohomology defines the coefficient systems on the base.
- [Pages and indexing](pages-and-indexing.md): the cohomological differential increases total degree and moves towards larger base degree.
- [Convergence and extensions](convergence-and-extensions.md): the decreasing filtration explains which groups on the limiting page assemble into $H^*(E;R)$.

## Proof depends on

- [Exact couples](exact-couples.md): the cohomology long exact sequences of consecutive inverse images build the sequence.

## Sources

- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.2, Theorem 1.14 and the local coefficient discussion that follows its proof.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.007), second edition, “The Leray–Serre spectral sequence I.”
