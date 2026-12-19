# Finite axis hits of a right-half-plane excursion

For $x'=y-f(x)$, $y'=-x$, suppose $f(0)=0$ and $f$ satisfies the inner negative and outer positive sign conditions, including $\liminf_{x\to+\infty}f(x)>0$. Write $L_+=\{(0,y):y>0\}$ and $L_-=\{(0,y):y<0\}$. In the open half-plane $x>0$:

1. A trajectory starting above $y=f(x)$ hits that graph in finite positive time.
2. A trajectory starting on or below the graph hits $L_-$ in finite positive time.
3. For the outer zero $\beta$, the trajectory through $(\beta,0)$ meets $L_+$ in finite negative time. This is the reference excursion used in the half-return comparison.

The two forward assertions use only the sign and regularity conditions, not oddness.

## Depends on

- [Local flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md): only the sign and regularity clauses are used here.

## Proof depends on

- [Crossing the nullcline in the right half-plane](crossing-the-nullcline-in-the-right-half-plane.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): a trajectory confined to a compact region cannot end there at a finite maximal time.
- [Shifted-circle confinement of right-half-plane arcs](shifted-circle-confinement-of-right-half-plane-arcs.md)

## Expansion

The shifted-circle estimate bounds the forward arcs and gives a backward bound while the reference arc stays in a bounded right-hand strip. Use the monotone-coordinate alternative to identify the finite forward exits (§7.1, Lemma 7.2, p. 211; §7.2, Lemma 7.7, p. 217). For the backward arc through $(\beta,0)$, justify that the strip bound applies until a finite exit through $L_+$ (Lemma 7.7, p. 217, and the reference orbit after (7.28), p. 218).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=228), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, conditions (ii)–(iii), p. 216, and the two forward assertions of Lemma 7.7, p. 217. The proof uses §7.1, Lemma 7.2, p. 211, whose proof is posed as an exercise in Problem 7.1, p. 214. For the backward assertion here, see the particular reference orbit through $(\beta,0)$ immediately after (7.28), p. 218.
