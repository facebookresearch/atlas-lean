# Transfer-current matrix on marked edges

In a finite simple network with conductances
$c$, choose a ground vertex and edge orientations. Let $A$ be the Laplacian with the ground
row and column removed and $B$ the restricted signed incidence columns of the marked edges.
The transfer matrix is $B^{\mathsf T}A^{-1}B\operatorname{diag}(c_e)$; for a connected network
with positive conductances its $(i,j)$ entry is the transfer current from edge $i$ to edge $j$.

## Sources

- A. Kassel and W. Wu, *Transfer current and pattern fields in spanning trees*, [§1, p. 2](https://arxiv.org/pdf/1312.2946v2#page=2), for the Green-function formula with the conductance of the second edge. Here the Green operator is grounded at one vertex.
