# The imaginary part of a normalized form on projections

Under u(1,1)=||u||=1 with phi=u(·,1), psi=u(1,·), projections p∈A,q∈B satisfy |Im u(p,q)|²≤phi(p)phi(1−p)psi(q)psi(1−q).

## Proof sketch

Put gamma=2phi(p)−1, delta=2psi(q)−1 and epsilon=4Im u(p,q). Test the form on the two-phase unitaries exp(i alpha)p+exp(i beta)(1−p) and q+exp(−i(alpha+beta))(1−q). Their imaginary part is one half of (gamma+delta)sin(alpha)−(gamma−delta)sin(beta)+epsilon(cos(alpha)−cos(beta)). Choosing the source’s two angles yields |epsilon|≤sqrt(1−gamma²)sqrt(1−delta²). At gamma or delta equal±1, the maximizing-angle derivative makes epsilon zero. Substitution gives the estimate.

## Depends on

- [The real part of a normalized form on self-adjoint elements](normalized-hermitian-real-part-bound.md)

## Sources

- Uffe Haagerup, The Grothendieck inequality for bilinear forms on C*-algebras, Advances in Mathematics 56 (1985), 93–116, DOI 10.1016/0001-8708(85)90026-X; scan of the published original — [source edition](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-haagerup/1980s/1985_The_Grothendieck_inequality_for_bilinear_forms_on_C-star_algebras.pdf), Lemma3.2 and its endpoint argument, printed pp.100–101.
