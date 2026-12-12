# de Gennes reptation scaling theorem

A long chain among fixed obstacles escapes its tube by curvilinear diffusion; the slowest relaxation time of tube survival is $L^2/(\pi^2D_c)\propto N^3$, and the self-diffusion coefficient scales as $N^{-2}$.

Let a chain of $N$ segments of Kuhn length $b>0$, bead friction $\zeta>0$, at temperature $T>0$ be confined by fixed obstacles to a tube of diameter $a>0$ with $a\ll b\sqrt N$, with primitive path length $L=Nb^2/a$ and curvilinear diffusion coefficient $D_c=k_BT/(N\zeta)$. The occupied fraction of the original tube evolves as diffusion on $[0,L]$ with absorbing ends.

**Theorem (de Gennes, 1971).** Under the hypotheses above the slowest relaxation time of tube survival is the reciprocal of the principal Dirichlet eigenvalue of $-D_c\,d^2/ds^2$ on $[0,L]$,

$$
\tau_d=\frac{L^2}{\pi^2D_c}=\frac{\zeta N^3b^4}{\pi^2k_BT\,a^2},
$$

and the centre-of-mass self-diffusion coefficient satisfies $D_G=c_0\,k_BT\,a^2/(N^2\zeta b^2)$ with a numerical constant $c_0>0$ independent of $N,a,b,\zeta,T$; in particular $D_G\propto N^{-2}$.

## Depends on

None.

## Proof depends on

- [Rouse bead-spring relaxation spectrum](rouse-model-relaxation-spectrum.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tube model with curvilinear Rouse diffusion along the primitive path
2. Tube survival as diffusion on an interval with absorbing ends and the principal Dirichlet eigenvalue of minus D_c times the second derivative
3. Disengagement time and the N^{-2} scaling of the self-diffusion coefficient

## Sources

- [P.-G. de Gennes, *Reptation of a polymer chain in the presence of fixed obstacles*, J. Chem. Phys. 55 (1971), 572-579](https://doi.org/10.1063/1.1675789)
