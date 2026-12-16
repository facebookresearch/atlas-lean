# Eshelby's ellipsoidal inclusion theorem

A uniform eigenstrain in an ellipsoidal region of an infinite isotropic elastic solid produces a uniform strain and stress inside the ellipsoid, given by a constant tensor that depends only on Poisson's ratio and the ellipsoid's shape.

Let $\mathbb{R}^3$ be filled with a homogeneous isotropic linear elastic solid with Lamé parameters $\lambda,\mu$, $\mu>0$, $3\lambda+2\mu>0$, Poisson's ratio $\nu$ and stiffness tensor $C_{ijkl}=\lambda\delta_{ij}\delta_{kl}+\mu(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})$. Let $\Omega=\{x:\sum_ix_i^2/a_i^2<1\}$ with $a_1,a_2,a_3>0$. Let $\varepsilon^*$ be a constant symmetric matrix, and consider the eigenstrain $\varepsilon^*\chi_\Omega$. Let $u$ be the displacement with $\nabla u\to0$ at infinity solving

$$\partial_j\big(C_{ijkl}(\partial_lu_k-\varepsilon^*_{kl}\chi_\Omega)\big)=0\quad\text{in}\quad\mathbb{R}^3,$$

and let $\varepsilon^c=\frac12(\nabla u+\nabla u^{\mathsf T})$ be the constrained strain.

1. (Uniformity) Inside $\Omega$ the constrained strain is uniform, $\varepsilon^c_{ij}=S_{ijkl}\varepsilon^*_{kl}$. The Eshelby tensor $S$ is constant and depends only on $\nu$ and the ratios $a_1:a_2:a_3$; in the principal axes it is expressible through elliptic integrals. The interior stress $\sigma=C:(S-I):\varepsilon^*$ is uniform as well.

2. (Sphere) For $a_1=a_2=a_3$,

    $$S_{ijkl}=\frac{5\nu-1}{15(1-\nu)}\delta_{ij}\delta_{kl}+\frac{4-5\nu}{15(1-\nu)}\big(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}\big),$$

    so a dilatational eigenstrain is multiplied by $(1+\nu)/(3(1-\nu))$ and a deviatoric one by $2(4-5\nu)/(15(1-\nu))$.

3. (Inhomogeneity) If instead $\Omega$ is filled with a different isotropic material of stiffness $C^*$ and the solid is loaded by a uniform remote strain $\varepsilon^\infty$, then the strain inside $\Omega$ is uniform and equals

    $$\varepsilon=\big[I+S\,C^{-1}(C^*-C)\big]^{-1}\varepsilon^\infty,$$

    whenever the bracketed fourth-order tensor is invertible on symmetric matrices.

## Depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Proof depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Sources

- J. D. Eshelby, The determination of the elastic field of an ellipsoidal inclusion, and related problems, *Proceedings of the Royal Society of London A* 241 (1957), pp. 376–396, [DOI:10.1098/rspa.1957.0133](https://doi.org/10.1098/rspa.1957.0133), credited for items 1 and 2 as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §2.9, pp. 56–68, and credited for the ellipsoidal inhomogeneity equivalent-inclusion equation in item 3 as presented in T. Mura, *Micromechanics of Defects in Solids*, 2nd ed., Martinus Nijhoff / Springer Netherlands (1987), [DOI:10.1007/978-94-009-3489-4](https://doi.org/10.1007/978-94-009-3489-4), Chapter 4 (Ellipsoidal inhomogeneities), pp. 177–239 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §2.9, pp. 56–68, for items 1 and 2 (not read; unverified).
- T. Mura, *Micromechanics of Defects in Solids*, 2nd ed., Martinus Nijhoff / Springer Netherlands (1987), [DOI:10.1007/978-94-009-3489-4](https://doi.org/10.1007/978-94-009-3489-4), Chapter 4 (Ellipsoidal inhomogeneities), pp. 177–239, for item 3 (not read; unverified).
