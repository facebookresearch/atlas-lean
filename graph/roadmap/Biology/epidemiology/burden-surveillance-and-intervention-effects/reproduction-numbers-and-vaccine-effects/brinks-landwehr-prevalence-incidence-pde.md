# Brinks–Landwehr partial differential equation linking prevalence and incidence of chronic disease

In the illness–death model of an irreversible chronic disease, age-specific prevalence $p(t,a)$ satisfies the first-order equation $(\partial_t+\partial_a)p=(1-p)\bigl(i-p(m_1-m_0)\bigr)$, which lets incidence be recovered from prevalence, general mortality and the mortality rate ratio.

Let healthy and diseased population densities $H(t,a)>0$ and $C(t,a)\ge 0$ at calendar time $t$ and age $a$ be continuously differentiable along the characteristics $t-a=\text{const}$ and satisfy $(\partial_t+\partial_a)H=-(m_0+i)H$ and $(\partial_t+\partial_a)C=iH-m_1C$, with continuous incidence $i\ge 0$ and mortality rates $m_0,m_1>0$ of healthy and diseased persons. Let $p=C/(H+C)$, the general mortality $m=(1-p)m_0+pm_1$ and the rate ratio $R=m_1/m_0$.

**Theorem (Brinks and Landwehr, 2015).** Under the hypotheses above,

$$
(\partial_t+\partial_a)\,p=(1-p)\Bigl(i-p\,\frac{m\,(R-1)}{1+p\,(R-1)}\Bigr),
$$

since $m_1-m_0=m_0(R-1)$ and $m_0=m/(1+p(R-1))$; consequently, where $p<1$ the incidence is determined by $i=\frac{(\partial_t+\partial_a)p}{1-p}+\frac{p\,m\,(R-1)}{1+p\,(R-1)}$, and given $i$, $m$, $R$ and $p=0$ at age $0$ the prevalence is the unique solution along each characteristic.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Illness-death compartment model in age and calendar time.
2. Differentiation of the prevalence ratio along characteristics.
3. Reformulation with general mortality and the mortality rate ratio, inversion for incidence and uniqueness along characteristics.

## Sources

- [R. Brinks and S. Landwehr, *A new relation between prevalence and incidence of a chronic disease*, Mathematical Medicine and Biology 32 (2015), 425-435](https://doi.org/10.1093/imammb/dqu024)
