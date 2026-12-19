# Bounded Hochschild cohomology with self coefficients

**Definition.** Let $M$ be a complex von Neumann algebra and, for each integer $m\geq 1$, let $C_b^m(M,M)$ be the space of bounded complex $m$-linear maps $M^m\to M$. Use the multiplication of $M$ for both coefficient actions. The Hochschild coboundary $d:C_b^m(M,M)\to C_b^{m+1}(M,M)$ is given by

$$
(dh)(x_0,\ldots,x_m)=x_0h(x_1,\ldots,x_m)+\sum_{j=0}^{m-1}(-1)^{j+1}h(x_0,\ldots,x_jx_{j+1},\ldots,x_m)+(-1)^{m+1}h(x_0,\ldots,x_{m-1})x_m.
$$

For an integer $k\geq 2$, the bounded Hochschild cohomology $H^k(M,M)$ is the quotient of the kernel of $d$ in degree $k$ by the image of $d$ from degree $k-1$. The kernel consists of cocycles and the image consists of coboundaries; the identity $d^2=0$ makes the quotient well defined. No separate ultraweak continuity or complete boundedness is imposed on the cochains.

For the algebraic construction, see [Hochschild Cohomology](../../../RingTheory/algebras-and-differentials/hochschild-and-cyclic-cohomology/hochschild-cochains/hochschild-cohomology.md).

## Sources

- E. Christensen, F. Pop, A. M. Sinclair and R. R. Smith, *Property Γ factors and the Hochschild cohomology problem*, Proc. Natl. Acad. Sci. USA 100 (2003), 3865–3869, <https://doi.org/10.1073/pnas.0737489100>, Section 2, the cohomology definitions preceding Theorem 2.1.
