# Bell–Evans–Polanyi Linear Barrier–Exothermicity Relation

When the barrier of each reaction in a family is the crossing point of a reactant curve and a product curve that are linear near the crossing with fixed slopes, the activation energy is an exact affine function of the reaction enthalpy, $E_a=E_0+\alpha\,\Delta H$, with $\alpha$ fixed by the two slopes.

Let $x\in\mathbb{R}$ be a reaction coordinate. A reaction of the family is described by a reactant curve and a product curve which, on an interval containing their crossing point, are the affine functions

$$
V_R(x)=s_R\,(x-x_R),\qquad V_P(x)=\Delta H+s_P\,(x-x_P),
$$

where energies are measured from the reactant reference energy $V_R(x_R)=0$, the product reference energy is $V_P(x_P)=\Delta H$ (the reaction enthalpy), $x_R < x_P$ are the reference positions, and the slopes $s_R$ and $s_P$ and the positions $x_R,x_P$ are the same for every member of the family, with $s_R\ne s_P$. The crossing point is $x^{\ddagger}$ with $V_R(x^{\ddagger})=V_P(x^{\ddagger})$, and the activation energy is $E_a=V_R(x^{\ddagger})$.

Theorem. For every member of the family,

$$
E_a=E_0+\alpha\,\Delta H,\qquad \alpha=\frac{s_R}{s_R-s_P},\qquad E_0=\frac{-s_Rs_P\,(x_P-x_R)}{s_R-s_P},
$$

where $E_0$ is the activation energy of the thermoneutral member ($\Delta H=0$). If $s_R>0>s_P$ (the reactant curve rises and the product curve falls along the coordinate), then $0 < \alpha < 1$ and $E_0>0$, so $E_a$ is a strictly increasing affine function of $\Delta H$: within the family, a more exothermic reaction has a strictly lower barrier, and the barrier changes by less than the change in reaction enthalpy.

The identity is exact whenever the crossing point lies in the interval where both curves are affine; for curved potential curves it holds to first order in the variation of $\Delta H$ about a reference member.

## Context

The Bell–Evans–Polanyi principle is the simplest linear free-energy relation, rationalizing why barriers within a homologous series of reactions track their thermodynamics. It underlies the Brønsted–Evans–Polanyi scaling relations used to screen catalysts in surface chemistry.

## Depends on

None.

## Proof depends on

None.

## Expansion

Solving $s_R(x-x_R)=\Delta H+s_P(x-x_P)$ gives $x^{\ddagger}=x_R+\bigl(\Delta H-s_P(x_P-x_R)\bigr)/(s_R-s_P)$, and substituting into $E_a=s_R(x^{\ddagger}-x_R)$ gives the affine identity. The bounds on $\alpha$ follow from $s_R-s_P>s_R>0$ when $s_P < 0$, and $E_0>0$ from $-s_Rs_P>0$ and $x_P>x_R$. The first-order version for smooth curves follows from the implicit function theorem applied to $V_R(x)-V_P(x;\Delta H)=0$ at a transversal crossing, which gives $dE_a/d\Delta H=V_R'(x^{\ddagger})/(V_R'(x^{\ddagger})-V_P'(x^{\ddagger}))$. Prerequisites are elementary: solving a linear equation, sign reasoning for the slope ratio, and the implicit function theorem for the curved version.

## Sources

- M. G. Evans and M. Polanyi, Inertia and driving force of chemical reactions, Trans. Faraday Soc. 34 (1938) 11–24. [doi:10.1039/tf9383400011](https://doi.org/10.1039/tf9383400011)
- R. P. Bell, The theory of reactions involving proton transfers, Proc. R. Soc. Lond. A 154 (1936) 414–429. [doi:10.1098/rspa.1936.0060](https://doi.org/10.1098/rspa.1936.0060)
