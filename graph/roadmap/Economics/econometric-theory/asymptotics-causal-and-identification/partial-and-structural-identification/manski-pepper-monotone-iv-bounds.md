# Manski-Pepper monotone instrumental variable bounds

Manski and Pepper replaced the instrumental-variable exclusion with the weaker requirement that mean potential outcomes are monotone in an observed variable, and derived sharp bounds by taking running suprema and infima of worst-case bounds, tightened further when combined with monotone treatment response.

**Setting.** A finite treatment set $\mathcal T$, outcomes in $[y_0,y_1]$ with finite endpoints, realized treatment $z$ and outcome $y=y(z)$, and an observed variable $v$ with finite ordered support $V$ and $\Pr(v=u)>0$ for $u\in V$. Monotone instrumental variable (MIV): $u_1\le u_2$ implies $\mathbb{E}[y(t)\mid v=u_1]\le\mathbb{E}[y(t)\mid v=u_2]$. The conditional worst-case bounds are $LB(t,u)=\mathbb{E}[y1\{z=t\}\mid v=u]+y_0\Pr(z\neq t\mid v=u)$ and $UB(t,u)=\mathbb{E}[y1\{z=t\}\mid v=u]+y_1\Pr(z\neq t\mid v=u)$.

**Theorem (Manski and Pepper 2000).** Under MIV the sharp bounds are

$$
\max_{u_1\in V,\ u_1\le u}LB(t,u_1)\le\mathbb{E}[y(t)\mid v=u]\le\min_{u_2\in V,\ u_2\ge u}UB(t,u_2),
$$

and sharp bounds on $\mathbb{E}[y(t)]$ follow by averaging these endpoints over the law of $v$. If the lower endpoint exceeds the upper one for some $u$, the MIV assumption is refuted. Under MIV together with monotone treatment response, the same formula with $LB,UB$ replaced by the conditional MTR bounds gives sharp bounds.

**Proof idea.** Any value of $\mathbb{E}[y(t)\mid v=u]$ must exceed every worst-case lower bound at smaller $u_1$ and fall below every upper bound at larger $u_2$; a monotone sequence of conditional means within the resulting envelopes, each attained as in the worst-case argument, gives sharpness.

## Depends on

- [Manski worst-case bounds on treatment effects](manski-worst-case-treatment-bounds.md)
- [Manski sharp bounds under monotone treatment response](manski-monotone-treatment-response.md)

## Proof depends on

None.

## Sources

- [C. F. Manski and J. V. Pepper, Monotone Instrumental Variables: With an Application to the Returns to Schooling, Econometrica 68 (2000), 997-1010](https://doi.org/10.1111/1468-0262.00144)
