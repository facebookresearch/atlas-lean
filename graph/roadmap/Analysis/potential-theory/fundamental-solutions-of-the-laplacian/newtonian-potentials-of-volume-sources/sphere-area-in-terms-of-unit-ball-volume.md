# Sphere area in terms of unit ball volume

**Lemma (Kinnunen, §4.5, Remark 4.23).** Let $n\ge 2$, let $v_n$ be the Euclidean volume of the unit ball in $\mathbb R^n$, and let $A_n(s)$ be the Euclidean surface area of the sphere of radius $s>0$ centered at the origin. Then

$$
A_n(s)=s^{n-1}A_n(1)=n v_n s^{n-1}.
$$

In the plane this gives the circle length $A_2(s)=2\pi s$ used in Step 3 of the proof of Theorem 4.19.

Dilation by $s$ gives the factor $s^{n-1}$. Integrating the areas of the concentric spheres of radii $0<t<1$ gives $v_n=\int_0^1 A_n(t)\,dt=A_n(1)/n$, which fixes the unit sphere's area.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)

## Proof depends on

- [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§4.5, Remark 4.23](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=119), p. 116 (surface-area scaling and normalization); [§4.5, proof of Theorem 4.19, Step 3](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=115), p. 112 (circle length).
