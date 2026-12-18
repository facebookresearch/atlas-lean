# Topp beta-cell mass, insulin and glucose bifurcation theorem

In the beta-cell mass, insulin and glucose model of Topp and colleagues, when both roots of the net beta-cell growth rate lie below the beta-cell-free glucose level there are two interior equilibria, a saddle and a candidate physiological state; they merge at a fold, beyond which beta-cell mass decays to zero.

Let $G,I,\beta\ge0$ satisfy $\dot G=R_0-(E_{G0}+S_II)G$, $\dot I=\beta q(G)-kI$, $q(G)=\sigma G^2/(\alpha+G^2)$, $\dot\beta=f(G)\beta$, $f(G)=-d_0+r_1G-r_2G^2$, all parameters positive. Put $G_0=R_0/E_{G0}$ and $d^*=r_1^2/(4r_2)$; for $d_0<d^*$ let $G_1<G_2$ be the roots of $f$. Interior equilibria are exactly the points with $f(G^*)=0$ and $0<G^*<G_0$; at one let $A=E_{G0}+S_II^*$, $B=S_IG^*$, $P=\beta^*q'(G^*)$, $D=\beta^*f'(G^*)$.

**Theorem (Topp, Promislow, deVries, Miura and Finegood, 2000).** Under the hypotheses above the pathological equilibrium $(G_0,0,0)$ has eigenvalues $-E_{G0}$, $-k$ and $f(G_0)$, so it is hyperbolic and asymptotically stable if $f(G_0)<0$ and unstable if $f(G_0)>0$. If $G_2<G_0$ there are two interior equilibria; the characteristic polynomial at each is

$$
\lambda^3+(A+k)\lambda^2+(Ak+BP)\lambda+Bq(G^*)D ,
$$

the $G_2$ equilibrium is a saddle, and the $G_1$ equilibrium is hyperbolic and asymptotically stable iff $(A+k)(Ak+BP)>Bq(G_1)D$. If $r_1/(2r_2)<G_0$, the two coalesce as $d_0\uparrow d^*$, and if $d_0>d^*$ then $\beta(t)\to0$ exponentially for every solution.

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Glucose, insulin and beta-cell mass model, its pathological equilibrium with eigenvalue f(G_0) in the beta direction, and interior equilibria at roots of f in (0, G_0)
2. Characteristic cubic at interior equilibria and the strict Routh-Hurwitz test for hyperbolic stability
3. Fold in the death rate at the double root, and exponential decay of beta-cell mass when f is negative everywhere

## Sources

- [B. Topp, K. Promislow, G. deVries, R. M. Miura and D. T. Finegood, *A model of beta-cell mass, insulin, and glucose kinetics: pathways to diabetes*, J. Theor. Biol. 206 (2000), 605-619](https://doi.org/10.1006/jtbi.2000.2150)
