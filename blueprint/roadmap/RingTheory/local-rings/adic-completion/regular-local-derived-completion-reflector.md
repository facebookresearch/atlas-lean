# The derived-complete module reflector over a regular local ring

Let $(R,\mathfrak m)$ be a complete regular Noetherian local ring. The full
subcategory of $L_0$-complete $R$-modules is abelian, with kernels and cokernels
computed in $R$-modules, and $L_0$ is left adjoint to its inclusion, with unit
$\eta_N:N\to L_0N$.

## Proof sketch

The completion units of the $L_sN$ and of ordinary adic completions are
isomorphisms; in particular $L_0\eta_N=\eta_{L_0N}$ is an isomorphism. A map
from $N$ to a complete target $Y$ factors as $\eta_Y^{-1} L_0(f)\eta_N$,
and applying $L_0$ proves uniqueness of the factor. Right exactness of
$L_0$ identifies the ordinary cokernel of a map between complete modules
with its completion. The image is complete as the kernel of its cokernel
map: for an epimorphism of complete modules, the long exact sequence of
$L_s$ and the higher acyclicity of the complete target identify the
ordinary kernel with its own completion. Apply this first to the map
from the codomain onto the cokernel, then to the map from the domain
onto the image. Thus ordinary kernels and cokernels stay in the subcategory.

## Depends on

- [Derived maximal-ideal completion of modules](derived-completion-of-regular-local-modules.md)

## Sources

- Mark Hovey and Neil P. Strickland, [*Morava K-theories and localisation*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), *Memoirs of the American Mathematical Society* 139 (1999), no. 666, Theorem A.6(a), (b), (e), (f), pp. 86–88.
- Tobias Barthel and Martin Frankland, [*Completed power operations for Morava E-theory*](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), *Algebraic & Geometric Topology* 15 (2015), 2065–2131, [DOI 10.2140/agt.2015.15.2065](https://doi.org/10.2140/agt.2015.15.2065), Proposition A.6(1) and Appendix A.2, pp. 2118–2121.
