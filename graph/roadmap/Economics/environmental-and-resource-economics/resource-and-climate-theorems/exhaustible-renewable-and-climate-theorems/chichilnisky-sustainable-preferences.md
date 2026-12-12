# Chichilnisky sustainable preferences

On bounded utility streams, the continuous linear welfare criteria that are sensitive to every generation and are neither dictatorships of the present nor of the future are exactly convex mixtures of a discounted sum and a purely finitely additive functional.

**Setting.** Utility streams are $u=(u_t)_{t\ge1}\in\ell^{\infty}$ and a welfare criterion is a continuous linear functional $W:\ell^{\infty}\to\mathbb{R}$, positive on nonnegative streams. $W$ is sensitive if raising $u_t$ for a single $t$ raises $W$. Normalize $W(\mathbf 1)=1$. Test the dictatorship axioms on streams $u,v,u',v'\in[0,1]^{\mathbb N}$. Within that domain, $W$ is a dictatorship of the present if whenever $W(u)>W(v)$ there is $N$ with $W(u')>W(v')$ for every $u',v'$ that agree with $u,v$ on $t\le N$. It is a dictatorship of the future if the corresponding implication holds for all replacements agreeing on $t>N$. Normalize the purely finitely additive component in the representation by $\varphi(\mathbf 1)=1$.

**Theorem (Chichilnisky 1996).** A sensitive continuous linear $W$ is neither a dictatorship of the present nor of the future if and only if

$$
W(u)=\alpha\sum_{t=1}^{\infty}\lambda_tu_t+(1-\alpha)\varphi(u),
$$

where $0<\alpha<1$, $\lambda_t>0$ with $\sum_t\lambda_t=1$, and $\varphi$ is a nonzero positive purely finitely additive functional, vanishing on every stream with finitely many nonzero terms.

## Expansion

- Decompose the dual of $\ell^{\infty}$ into a countably additive part in $\ell^{1}$ and a purely finitely additive part.
- Show a functional with zero purely finitely additive part is a dictatorship of the present, by tail insensitivity of summable weights.
- Show a functional with zero countably additive part is a dictatorship of the future, since it ignores every finite horizon.
- Sensitivity forces all $\lambda_t>0$; normalization gives the convex mixture with both weights positive.

## Depends on

None.

## Proof depends on

None.

## Sources

- Chichilnisky (1996), An axiomatic approach to sustainable development, Social Choice and Welfare 13, 231-257.
- [Climate Policy Without Intertemporal Dictatorship: Chichilnisky Criterion Versus Classical Utilitarianism in DICE, Climate Change Economics (2018)](https://doi.org/10.1142/s2010007818500021) (later application of the criterion)
