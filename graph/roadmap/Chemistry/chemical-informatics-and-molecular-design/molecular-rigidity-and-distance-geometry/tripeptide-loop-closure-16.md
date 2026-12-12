# Tripeptide Loop-Closure Degree-16 Theorem

Closing a backbone loop through three residues with rigid bond geometry and planar peptides reduces to three biquadratic equations whose elimination gives one polynomial of degree $16$, so a nondegenerate loop-closure problem has at most $16$ real solutions.

Consider three residues with alpha-carbons $A_1,A_2,A_3$ in a backbone chain $N_1A_1C_1\cdots N_2A_2C_2\cdots N_3A_3C_3$. All bond lengths and bond angles are fixed, and each peptide unit between $A_i$ and $A_{i+1}$ ($i=1,2$) is a rigid body because its peptide torsion is fixed. The anchor atoms $N_1,A_1$ and $A_3,C_3$ are fixed in space. The unknowns are the six backbone torsions $\phi_i$ about $N_iA_i$ and $\psi_i$ about $A_iC_i$, $i=1,2,3$; a closure solution is a choice of these torsions for which the chain built from the first anchor reproduces the second anchor.

Because $A_1$ and $A_3$ are fixed and the peptide units are rigid, the triangle $A_1A_2A_3$ has fixed side lengths. Let $\sigma_3$ be the rotation angle of this triangle about the axis $A_1A_3$, and $\sigma_1,\sigma_2$ the rotation angles of the two peptide units about their axes $A_1A_2$ and $A_2A_3$. Closure solutions correspond bijectively to triples $(\sigma_1,\sigma_2,\sigma_3)\in(\mathbb{R}/2\pi\mathbb{Z})^3$ for which the bond angle $\angle N_iA_iC_i$ takes its fixed value at each $i$, three equations of the form

$$
F_1(\sigma_3,\sigma_1)=0,\qquad F_2(\sigma_1,\sigma_2)=0,\qquad F_3(\sigma_2,\sigma_3)=0,
$$

where each $F_i$ is affine-linear separately in $(\cos\sigma,\sin\sigma)$ of each of its two angles.

**Theorem.** With half-angle variables $\tau_i=\tan(\sigma_i/2)$, the three equations become polynomial equations $P_1(\tau_3,\tau_1)=P_2(\tau_1,\tau_2)=P_3(\tau_2,\tau_3)=0$ of degree at most $2$ in each variable. Eliminating $\tau_2$ and $\tau_3$ by resultants yields a univariate polynomial in $\tau_1$ of degree at most $16$ that vanishes at every solution. Consequently, if the closure problem has finitely many solutions, it has at most $16$ of them; for generic geometry the polynomial has degree exactly $16$ and is not identically zero.

## Context

Loop closure is the inverse-kinematics problem at the heart of protein loop modeling and Monte Carlo moves that change local backbone conformation while keeping the rest fixed. The degree-16 bound, going back to Go and Scheraga's ring-closure analysis, guarantees that all solutions can be found exactly by polynomial root finding.

## Depends on

None.

## Proof depends on

None.

## Expansion

The geometric reduction uses that $\angle N_iA_iC_i$ depends only on the unit directions of $A_iN_i$ and $A_iC_i$, each obtained from a fixed vector by a rotation through one of the angles, so its cosine is a product of two affine functions of $(\cos\sigma,\sin\sigma)$ of the two relevant angles. Substituting $\cos\sigma=(1-\tau^2)/(1+\tau^2)$ and $\sin\sigma=2\tau/(1+\tau^2)$ and clearing denominators gives biquadratic polynomials, with $\sigma=\pi$ handled by working in $(\mathbb{P}^1)^3$. The multihomogeneous Bezout number of three equations of bidegree $(2,2)$ in the cyclic variable pattern is the coefficient of $x_1x_2x_3$ in $(2x_3+2x_1)(2x_1+2x_2)(2x_2+2x_3)$, which is $16$, bounding the isolated solutions; the Sylvester or Dixon resultant realizes this bound as a degree-16 polynomial in $\tau_1$. Needed sub-lemmas: the bijection between torsion solutions and angle triples, the half-angle substitution, multihomogeneous Bezout bounds on $(\mathbb{P}^1)^3$, and resultant degree bounds.

## Sources

- [E. A. Coutsias, C. Seok, M. P. Jacobson, K. A. Dill, A kinematic view of loop closure, Journal of Computational Chemistry 25 (2004) 510-528](https://doi.org/10.1002/jcc.10416)
- [N. Go, H. A. Scheraga, Ring closure and local conformational deformations of chain molecules, Macromolecules 3 (1970) 178-187](https://doi.org/10.1021/ma60014a012)
