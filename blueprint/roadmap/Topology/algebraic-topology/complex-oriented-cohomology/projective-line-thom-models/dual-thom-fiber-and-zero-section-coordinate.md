# The dual Thom homeomorphism has the positive fiber coordinate

Relabel the Thom target by $f_0=e_*$ and $f_{i+1}=e_i$. The compactified fiber over the old line $\mathbb C e_0$ is

$$
t\longmapsto[t f_0+f_1],
$$

the standard based projective line with positive complex orientation. The zero section becomes the projectivization of the coordinate shift $(v_0,v_1,\ldots)\mapsto(0,v_0,v_1,\ldots)$, which is homotopic to the identity after the fixed coordinate identifications.

## Proof sketch

The finite fiber formula [e_0,phi(e_0)] becomes [t e_0+e_1] after the specified relabeling. It is holomorphic of degree+1 on the compactified complex line, including the point at infinity. For the zero section use the linear homotopy A_t(v)=(1−t)v+t s(v). No nonzero finite-support vector is sent to zero; inspect its first nonzero coordinate for t<1 and use injectivity of s at t=1. The maps commute with circle scalars and therefore descend to projective spaces. They are continuous on every finite stage, hence globally with the stated weak topology and compact-cylinder product comparison. The literal zero section is the unbased projective shift s under this fixed Thom homeomorphism. Its actual based cohomology map has domain CP^infinity_+, with the disjoint point sent to the Thom basepoint; adding that point makes the raw shift interpolation based and gives the Euler-coordinate comparison. If a based representative at the projective base line is desired, put a=1-t, b=t and rho=sqrt(a^2+b^2), and let B_t have matrix [[a,b],[-b,a]]/rho on span(e_0,e_1) and be the identity on all other coordinates. Then [B_t A_t] is a based projective homotopy from id to [Us], where U=B_1; B_t A_t(e_0)=rho e_0. [Us] is a based representative of the unbased zero-section class, not the literal zero section; [B_t] separately gives the unbased unitary comparison. All these linear maps preserve finite support; the compact-cylinder product theorem gives continuity stage by stage. The correction is complex-linear and does not reverse the positive fiber orientation.

## Depends on

- [finite dual line thom projective homeomorphism](finite-dual-line-thom-projective-homeomorphism.md)
- [line power thom stage colimit](line-power-thom-stage-colimit.md)
- [complex projective hopf system](complex-projective-hopf-system.md)

## Proof depends on

- [locally compact factor k product](../../../compactness/compactly-generated-spaces/locally-compact-factor-k-product.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press2002; checked author book edition. — [checked source](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Example1B.3 p.88, the nonzero-vector shift interpolation; use its projectivization here.
- M.F.Atiyah, Thom complexes, Proceedings of the London Mathematical Society(3)11(1961)291–310. — [checked source](https://doi.org/10.1112/plms/s3-11.1.291), Proposition4.3 p.304, the fiberwise dual coordinate; the positive complex orientation is checked directly from t↦[t:1].
