# Chern numbers and the Newton number

For a closed stably complex manifold $M$ of real dimension $2d$, its Chern numbers pair degree $2d$ products of Chern classes of the stable tangent bundle with its fundamental class. The Chern classes extend over a stable complex bordism, so their evaluations on its oriented boundary vanish. For $d>0$, the **Newton number** is the evaluation of the degree $2d$ Newton polynomial $s_d$, which in Chern roots is the sum of the $d$-th powers. It is additive for direct sums of bundles, so its evaluation vanishes on Cartesian products of positive-dimensional manifolds of total real dimension $2d$. It gives a homomorphism on the degree $2d$ indecomposables of the complex bordism ring.

For example, let $H\subset\mathbb{CP}^i\times\mathbb{CP}^j$ be a smooth hypersurface of bidegree $(1,1)$, with $i,j\geq2$ and $d=i+j-1$. Its normal line has first Chern class $x+y$ for the two hyperplane classes. The tangent-normal sum identity gives $s_d(TH)=-(x+y)^d|_H$: the ambient Newton classes vanish by dimension. The class dual to $H$ in the product is $x+y$. The Newton number is therefore the negative coefficient of $x^iy^j$ in $(x+y)^{i+j}$, namely $-\binom{i+j}{i}$.

## Depends on

- [Chern classes in a complex oriented theory](chern-classes.md)
- [Fundamental class of a closed oriented manifold](../orientation-duality/fundamental-class.md)
- [Pontryagin–Thom identification of complex bordism](pontryagin-thom.md)

## Proof depends on

- [Thom isomorphism for complex bundles](thom-isomorphism.md), for the class dual to the transverse zero set of the ambient line bundle.
- [Relative fundamental class](../orientation-duality/relative-fundamental-class.md), for the vanishing of the evaluations on oriented boundaries.
- [Cohomology of projective space](../homology-cohomology/projective-space-cohomology.md), for the ring truncations and the evaluation of the top monomial.

## Sources

- J. F. Adams, *Stable Homotopy and Generalised Homology*, Part II, §§6 and 10, characteristic numbers and computations in $\pi_*(MU)$.
- Victor Buchstaber and Taras Panov, [*Toric Topology*](https://arxiv.org/abs/1210.2368), Mathematical Surveys and Monographs **204**, American Mathematical Society, 2015, Appendix D, §5, pp. 453–455: Proposition D.5.1, equation (D.8) and Corollary D.5.2 for the Newton number and indecomposables, and Construction D.5.4, Proposition D.5.5 and Lemma D.5.6 for the Milnor hypersurface calculation.
