# Gabaix-Landier CEO pay and firm size

Assigning CEO talent to Pareto-distributed firm sizes with extreme-value talent spacing gives pay that is a power of own firm size times a power of reference firm size, so multiplying all firm sizes by $\lambda$ multiplies pay by $\lambda^{\gamma}$, where $\gamma$ is the exponent of firm size in the value a CEO creates. Pay scales one for one with typical firm size when $\gamma=1$.

**Setting.** Firms and CEOs are indexed by rank $n\ge1$. Firm size is $S(n)=An^{-\alpha}$ and talent satisfies $T'(n)=-Bn^{\beta-1}$, with $A,B,\alpha,\beta>0$. A CEO of talent $T$ at a firm of size $S$ raises firm value by $CTS^{\gamma}$, with $C,\gamma>0$, and $\alpha\gamma>\beta$. Pay of the lowest ranks is normalized by $w(n)\to0$ as $n\to\infty$. Fix a reference rank $n_*$ with size $S_*=S(n_*)$.

**Theorem (Gabaix and Landier 2008).** In competitive equilibrium the $n$th most talented CEO runs the $n$th largest firm, and pay is

$$
w(n)=D(n_*)\,S_*^{\beta/\alpha}\,S(n)^{\gamma-\beta/\alpha},\qquad D(n_*)=\frac{-C\,n_*T'(n_*)}{\alpha\gamma-\beta}.
$$

In particular, with $\gamma=1$, multiplying every firm size by $\lambda>0$ multiplies every CEO's pay by $\lambda$.

## Expansion

- Value creation $CTS^{\gamma}$ is supermodular in talent and size, so the competitive assignment is positively assortative by rank.
- The CEO's no-envy condition gives $w'(n)=CS(n)^{\gamma}T'(n)$.
- Integrating from $n$ to infinity under $\alpha\gamma>\beta$ gives $w(n)=A^{\gamma}BC\,n^{\beta-\alpha\gamma}/(\alpha\gamma-\beta)$.
- Substitute $n=(S/A)^{-1/\alpha}$ and $-n_*T'(n_*)=Bn_*^{\beta}$ to obtain the reference-size form and the scaling property.

## Depends on

- [Assignment economy of worker skills to jobs](skill-job-assignment-economy.md)

## Proof depends on

- [Becker supermodularity and positive assortative matching](becker-positive-assortative-matching.md)

## Sources

- [Gabaix and Landier (2008), Why Has CEO Pay Increased So Much?, Quarterly Journal of Economics 123, 49-100](https://doi.org/10.1162/qjec.2008.123.1.49)
