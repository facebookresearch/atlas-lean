# Bremermann–Thieme competitive exclusion principle for pathogen strains

If pathogen strains share their hosts' susceptibility so that $\dot I_j=(\beta_j\sigma(t)-c_j)I_j$ for a common nonnegative factor $\sigma(t)$, then every strain with a smaller ratio $\beta_j/c_j$ than strain $1$ dies out whenever $I_1$ stays bounded: competitive exclusion selects the largest basic reproduction number.

Let strains $j=1,\dots,n$ have transmission coefficients $\beta_j>0$ and total exit rates $c_j>0$ (death, disease-induced death and recovery), and let the infected densities satisfy $\dot I_j=(\beta_j\sigma(t)-c_j)I_j$, where $\sigma:[0,\infty)\to[0,\infty)$ is continuous and common to all strains: the susceptible density for mass-action incidence, or the susceptible fraction for standard incidence, with any host demography, for instance logistic host growth to an environmental carrying capacity $K$ as in the source. With $\sigma_0$ the disease-free value of $\sigma$, let $R_j=\beta_j\sigma_0/c_j$.

**Theorem (Bremermann and Thieme, 1989).** Under the hypotheses above, suppose $R_1>R_j$ for some $j$, $I_1(0)>0$ and $\sup_{t\ge 0}I_1(t)<\infty$. If $I_j(0)=0$ then $I_j\equiv 0$; if $I_j(0)>0$ then

$$
I_j(t)\le C\,e^{-\left(\frac{c_j}{\beta_j}-\frac{c_1}{\beta_1}\right)\beta_j t}\ \longrightarrow\ 0\qquad(t\to\infty)
$$

for a constant $C$ depending on the initial data and $\sup I_1$, because $I_1$ and $I_j$ stay positive and $\frac{d}{dt}\bigl(\frac{1}{\beta_j}\ln I_j-\frac{1}{\beta_1}\ln I_1\bigr)=\frac{c_1}{\beta_1}-\frac{c_j}{\beta_j}<0$; in particular, if strain $1$ has the strictly largest reproduction number, all other strains die out, so evolution in this class of models maximizes $R_0$.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multi-strain models with a common susceptibility factor and the strain reproduction numbers.
2. Logarithmic comparison of strain densities and the exponential decay estimate.
3. Competitive exclusion of all strains with smaller reproduction number and the $R_0$-maximization principle.

## Sources

- [H. J. Bremermann and H. R. Thieme, *A competitive exclusion principle for pathogen virulence*, Journal of Mathematical Biology 27 (1989), 179-190](https://doi.org/10.1007/BF00276102)
