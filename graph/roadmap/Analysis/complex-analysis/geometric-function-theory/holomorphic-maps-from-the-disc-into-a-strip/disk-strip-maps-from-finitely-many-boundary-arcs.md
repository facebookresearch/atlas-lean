# Disk-to-strip maps whose real parts mark finitely many boundary arcs

Fix $N\ge1$. Let $A$ be a union of $N$ open arcs of the unit circle, each of positive length and separated from the next by a gap of positive length. Lift their endpoints to angles $\alpha_1<\beta_1<\cdots<\alpha_N<\beta_N<\alpha_1+2\pi$, with the arcs traversed from $\alpha_j$ to $\beta_j$. Write $p=\sum_j(\beta_j-\alpha_j)/(2\pi)$. The normalized Schwarz integral

$$
 C_A(z)=\frac{1}{2\pi}\sum_{j=1}^N\int_{\alpha_j}^{\beta_j}\frac{e^{it}+z}{e^{it}-z}\,dt
$$

maps the open disk holomorphically into $0<\operatorname{Re}w<1$ and satisfies $C_A(0)=p$. Set $H_A=e^{i\pi C_A}$ and $B_A=(H_A-i)/(H_A+i)$. Then

$$
 H_A(z)=e^{i\pi p}\prod_{j=1}^N\frac{1-ze^{-i\beta_j}}{1-ze^{-i\alpha_j}}.
$$

The assignment $A\mapsto B_A$ is a bijection onto the finite Blaschke products $B$ of degree $N$ with $\operatorname{Re}B(0)=0$. The inverse is a boundary operation: take the preimage of the **open upper semicircle** under the continuous boundary map. The starting endpoints map to $1$, and the ending endpoints to $-1$.

## Depends on

- [The open unit disc $D$](d.md)
- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)

## Proof depends on

- [Poisson Integral eq re herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral-eq-re-herglotz-integral.md)
- [The Poisson kernel has average one](../../../potential-theory/poisson-integral-formula-on-a-disc/circle-average-poisson-kernel.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md)

## Expansion

A good expansion links:

- a page defining finite Blaschke products of degree $N$ (a special case of [Blaschke products](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-product.md));
- a page computing the Schwarz integral of the indicator of an arc in closed form by the principal logarithm;
- a page stating that a function holomorphic on the disk, continuous on the closed disk and of modulus one on the circle, with finitely many zeros in the disk, is a finite Blaschke product;
- a page stating that the boundary argument of a finite Blaschke product of degree $N$ is strictly increasing and increases by $2\pi N$ around the circle;
- a page stating that a nonconstant complex polynomial has a root (the fundamental theorem of algebra);
- [the maximum modulus principle](../../cauchy-theory/maximum-modulus-principle.md), for the Blaschke form.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.19, (3.92)–(3.93), printed p. 120, for the disk Herglotz integral and its normalization at zero. The main result is derived here.
