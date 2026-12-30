# Source–sink equilibrium in a two-habitat quantitative-trait model

Consider two habitats with trait optima $-\theta$ and $\theta$, respective growth rates
$r_{\max,1}$ and $r_{\max,2}$ at those optima, and competition coefficients $\kappa_1,\kappa_2>0$.
There is no mutation and both populations are concentrated at $-\theta$, with trait measures
$N_i\delta_{-\theta}$ for population sizes $N_i\ge 0$. The mean trait in each nonempty habitat
is $-\theta$ and its variance is zero. With quadratic selection of coefficient $s_2$ in habitat 2,
write $a=r_{\max,2}-4s_2\theta^2$ for its growth rate at $-\theta$.

With one-way migration from habitat 1 to habitat 2 at rate $m_1$ per individual ($m_2=0$),
the population-size equations for these monomorphic populations are

$$
\frac{dN_1}{dt} = N_1(r_{\max,1}-\kappa_1N_1)-m_1N_1,
\qquad
\frac{dN_2}{dt} = N_2(a-\kappa_2N_2)+m_1N_1.
$$

If $0<m_1<r_{\max,1}$, the unique equilibrium with $N_1>0$ and $N_2\ge 0$ has
population sizes

$$
N_1^* = \frac{r_{\max,1}-m_1}{\kappa_1},
\qquad
N_2^* = B(m_1) > 0,
\qquad
B(m) = \frac{a+\sqrt{a^2+4\kappa_2 m(r_{\max,1}-m)/\kappa_1}}{2\kappa_2}.
$$

In particular the sink has positive size even when $a<0$. Without immigration
($m_1=m_2=0$), the same branch has value $B(0)=\max(a,0)/\kappa_2$, zero when $a\le 0$.

## Remarks

The source's claims beyond the statement above.

In the more general model (§2, equations (1)–(5), not read; unverified), write $n_i(t,z)$
for the phenotype density, $\theta_i$ for the habitat optimum, and
$r_i(z)=r_{\max,i}-s_i(z-\theta_i)^2$ for trait-dependent growth. With mutation rate $U$
and mean-zero mutation kernel $\mu$, the density equations for $(i,j)\in\{(1,2),(2,1)\}$ are

$$
\partial_t n_i(t,z) = U\Bigl(\int n_i(t,z+y)\mu(y)\,dy-n_i(t,z)\Bigr)
+ n_i(t,z)\Bigl(r_i(z)-\kappa_i\int n_i(t,y)\,dy\Bigr) + m_j n_j(t,z)-m_i n_i(t,z).
$$

With $N_i=\int n_i$, trait mean $\mu_i$ and trait variance $\sigma_i^2$, the population-size
equation is

$$
\frac{dN_i}{dt}=N_i(r_{\max,i}-\kappa_i N_i)
-s_iN_i\bigl((\mu_i-\theta_i)^2+\sigma_i^2\bigr)+m_jN_j-m_iN_i.
$$

Mirrahimi and Gandon (§3, source–sink case, not read; unverified) give the parameter condition
for the monomorphic state rather than a dimorphic state to be the evolutionary equilibrium,
and the small-mutation corrections to the trait distributions.

## Sources

- S. Mirrahimi and S. Gandon, "Evolution of specialization in heterogeneous environments: equilibrium between selection, mutation and migration", *Genetics* 214 (2020), <https://doi.org/10.1534/genetics.119.302868> (PMC7017023). Section 2, equations (1)–(5), and the source–sink scenario of Section 3.
