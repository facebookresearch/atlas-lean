# Exceptional scalar shifts along a cyclic vector

Let $A$ be bounded and self-adjoint on a nonzero complex Hilbert space, with a cyclic vector $v$: the polynomial multiples $p(A)v$ are dense. Write $U_v$ for the cyclic spectral representation on $L^2(\mu_v)$ taking $v$ to $1$ and $A$ to multiplication by the real spectral variable. For any $u$ put $h=U_vu$. The scalars $z$ for which $u+zv$ is **not** cyclic are precisely

$$
\{z\in\mathbb C:\mu_v(\{\lambda:h(\lambda)=-z\})>0\}.
$$

This set is at most countable, but it can be dense in $\mathbb C$. In the Hilbert-space norm, the set of cyclic vectors of $A$ is a dense $G_\delta$ (a countable intersection of open sets).

## Depends on

- [Scalar spectral measure of a vector](exists-spectral-measure.md): the scalar measure of $v$ is finite, of mass $\|v\|^2$, and supported on the compact real spectrum. Positive measure of a level set does not depend on a choice of representative for $h$.

## Proof depends on

- [Changing the generator of a cyclic spectral model](changing-the-cyclic-generator.md): in the chosen coordinates $u+zv$ is $h+z$. For a coordinate vector $g$, its polynomial multiples vanish on $\{g=0\}$. Their closure is all of $L^2$ off that set: multiplication by $g$ is an isometry from $L^2(|g|^2\mu_v)$ onto those functions, with inverse given by division on $\{g\ne0\}$. Polynomials are dense for the finite weighted measure on the compact real spectrum: continuous functions are dense by regularity, and polynomial approximation is uniform there. Thus cyclicity is exactly nonvanishing almost everywhere.
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): distinct level sets are disjoint. For any positive integer $k$ only finitely many can have mass at least $1/k$, since their masses sum to at most $\|v\|^2$. Taking the union in $k$ gives countability. Arbitrarily small $z$ outside this set exist, proving norm density of cyclic vectors. For a dense exceptional set enumerate the distinct Gaussian rationals $z_j\in\mathbb Q+i\mathbb Q$, $j\ge1$. Give $1/j$ mass $2^{-j}/(1+|z_j|^2)$ and no mass elsewhere; let $A$ multiply by the coordinate, $v=1$, and $u(1/j)=-z_j$. Here $A$ is bounded, polynomials are dense by the same approximation argument, and $u$ is square-integrable. The exceptional shifts are exactly the enumerated rationals.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): polynomials with Gaussian-rational coefficients applied to $v$ supply a countable dense set $d_j$. For each pair of positive integers $j,k$, take the union over complex polynomials $p$ of the open sets $\{w:\|p(A)w-d_j\|<1/k\}$. The sets are open since $A$ is bounded. The intersection of these unions over $j,k$ consists exactly of the cyclic vectors, proving the $G_\delta$ assertion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=117), AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.35)–(3.38) and the definition of a cyclic vector, printed pp. 105–106. The scalar-coordinate representation is the source input; the exceptional-level-set formula, dense exceptional example and topological conclusion are deductions in the bounded case.
