# Balanced growth states correspond to feasible flux fractions

In the flux-fraction formulation of growth balance analysis, balanced growth states with positive growth rate and positive total protein correspond to feasible flux fractions with positive growth function, the growth rate being the value of the growth function.

**Setting.** Use the [flux-fraction formulation of growth balance analysis](flux-fraction-formulation-of-growth-balance-analysis.md): a model $(M,\tau,\rho)$ in environment $x$, balanced growth states $(c,p,v)$, flux fractions, the growth function $\mu(f)$ and the constraints $\gamma^{\mathsf T}f=1$, $f\odot\tau(f)\ge0$, $Mf\ge0$.

**Statement.**

1. If $(c,p,v)$ is a balanced growth state with growth rate $\mu>0$ and $c^a>0$, then $f=v/(\mu\rho)$ satisfies the three constraints, $f^{\mathsf T}\tau(f)\ne0$, and $\mu(f)=\mu$.
2. Conversely, if $f$ satisfies the three constraints, $\tau(f)$ is defined, $f^{\mathsf T}\tau(f)\ne0$ and $\mu(f)>0$, then $c=\rho Mf$, $v=\mu(f)\rho f$ and $p=\mu(f)\rho\,f\odot\tau(f)$ form a balanced growth state with growth rate $\mu(f)$.

## Depends on

- [Flux-fraction formulation of growth balance analysis](flux-fraction-formulation-of-growth-balance-analysis.md)

## Proof depends on

- [Flux-fraction formulation of growth balance analysis](flux-fraction-formulation-of-growth-balance-analysis.md)

## Expansion

*Proof of 1.* With $b=c/\rho$, $Mf=Mv/(\mu\rho)=c/\rho=b\ge0$. Summing rows, $\gamma^{\mathsf T}f=\sum_ib^i=\rho/\rho=1$. Since $\tau(f)=\tau(\rho Mf,x)=\tau(c,x)$, $f\odot\tau(f)=p/(\mu\rho)\ge0$. Finally $\mu f^{\mathsf T}\tau(f)=\sum_jp_j/\rho=c^a/\rho=b^a=M^a_rf_r$, the last step because $M^a_j=0$ for $j\ne r$; as $c^a>0$, $f^{\mathsf T}\tau(f)\ne0$ and $\mu(f)=\mu$.

*Proof of 2.* Write $\mu=\mu(f)$. Then $Mv=\mu\rho Mf=\mu c$, and $p=v\odot\tau(c,x)$ because $\tau(f)=\tau(\rho Mf,x)$. Next, $\sum_jp_j=\mu\rho f^{\mathsf T}\tau(f)=\rho M^a_rf_r=c^a$ by the definition of $\mu(f)$. The density holds because $\sum_ic^i=\rho\sum_i(Mf)^i=\rho\gamma^{\mathsf T}f=\rho$. Nonnegativity follows from $Mf\ge0$, $\mu>0$ and $f\odot\tau(f)\ge0$.

*Source.* The source states the content of part 2 in prose ("any solution to the growth function automatically respects internal mass conservation, protein density and the kinetic constraints", with the surface balance enforced separately) and derives part 1 in the course of its reformulation. The positivity hypotheses $c^a>0$ and $\mu(f)>0$ are the conditions under which the source's divisions are defined.

*Related formulation.* The [growth equation of a balanced growth state](../../../../systems-biology/metabolic-networks/growth-balance-analysis/growth-equation-of-a-balanced-growth-state.md), item 4, gives investment and growth equations with a converse feasibility condition for a square invertible active stoichiometric matrix. The flux-fraction correspondence above retains all reaction columns and requires no matrix inverse.

## Sources

- H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher, *Mathematical properties of optimal fluxes in cellular reaction networks at balanced growth*, PLoS Computational Biology 19 (2023) e1011156, <https://doi.org/10.1371/journal.pcbi.1011156>, read in the published open-access version (PubMed Central PMC10275479), MathML: "A reformulation in terms of flux fractions f", Eqs. (9)–(21) and the paragraph after Eq. (18).
