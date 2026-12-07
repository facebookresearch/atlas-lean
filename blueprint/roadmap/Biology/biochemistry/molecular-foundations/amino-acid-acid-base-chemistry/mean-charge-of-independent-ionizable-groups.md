# Mean charge of independent ionizable groups

If a molecule's ionizable groups take up and lose protons independently of one another, its mean charge is the sum of one Henderson–Hasselbalch term per group: $+1/(1+10^{\mathrm{pH}-pk_g})$ for a basic group and $-1/(1+10^{pk_g-\mathrm{pH}})$ for an acidic one.

**Setting.** A molecule carries finitely many ionizable groups $g\in G=G_{\mathrm a}\sqcup G_{\mathrm b}$, at least one: each acidic group $g\in G_{\mathrm a}$ has charge $0$ when protonated and $-1$ when not (a carboxyl, thiol or phenol group), each basic group $g\in G_{\mathrm b}$ has charge $+1$ when protonated and $0$ when not (an ammonium, guanidinium or imidazolium group), and the rest of the molecule carries no charge. *Independence* is the assumption that each group $g$ has its own microscopic acid constant $k_g>0$ (M), $pk_g=-\log_{10}k_g$, whatever the states of the other groups: with ideal activities, the equilibrium population of any protonation microstate $\sigma\subseteq G$ (the set of protonated groups) is proportional to $\prod_{g\in\sigma}(h/k_g)$.

**Statement.** Let $h=10^{-\mathrm{pH}}>0$, $N=|G|$ and $z_0=-|G_{\mathrm a}|$. The molecule's [mean charge](proton-binding-polynomial-and-mean-charge.md) is

$$Z(\mathrm{pH})=\sum_{g\in G_{\mathrm b}}\frac{1}{1+10^{\,\mathrm{pH}-pk_g}}\;-\;\sum_{g\in G_{\mathrm a}}\frac{1}{1+10^{\,pk_g-\mathrm{pH}}} .$$

The group constants $k_g$ are microscopic; they are not in general the macroscopic stepwise constants of the binding polynomial. The independence assumption is a model: in real molecules nearby charges shift each other's $pK_a$ values.

## Context

Undergraduate to graduate biochemistry. This is the standard way to estimate the charge of a peptide or protein from its sequence: count its ionizable side chains and termini and add Henderson–Hasselbalch terms. Its accuracy is limited by the choice of $pK_a$ values (published residue $pK_a$ sets differ) and by everything the model leaves out: interactions between charges, burial, disulfide bonds, post-translational modifications.

## Depends on

- [Proton binding polynomial and mean charge](proton-binding-polynomial-and-mean-charge.md)
- [Henderson–Hasselbalch equation](henderson-hasselbalch-equation.md)

## Proof depends on

- [Proton binding polynomial and mean charge](proton-binding-polynomial-and-mean-charge.md)
- [Mean occupancy as a logarithmic derivative of the binding polynomial](../cooperativity-and-allostery/mean-occupancy-as-logarithmic-derivative.md)
- [Henderson–Hasselbalch equation](henderson-hasselbalch-equation.md)

## Expansion

To compute the mean charge, sum the microstate weights by their number of protons. Expanding the product gives $P(h)=\prod_{g\in G}(1+h/k_g)$, with the weight of states of size $i$ as its coefficient $\beta_i h^i$. By the [logarithmic-derivative identity](../cooperativity-and-allostery/mean-occupancy-as-logarithmic-derivative.md), $\langle i\rangle=hP'(h)/P(h)=\sum_g(h/k_g)/(1+h/k_g)$. Each summand is the protonated fraction $1/(1+10^{\mathrm{pH}-pk_g})$ from the Henderson–Hasselbalch equation. Finally $Z=-|G_{\mathrm a}|+\langle i\rangle$; subtracting one from each acidic-group fraction gives its negative term in the displayed sum.

## Sources

- L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55, <https://doi.org/10.1186/s13062-016-0159-9>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5075173/>, Methods, first subsection: Eqs. 1 and 2 (the charge sums for negatively and positively charged residues), the rule that the net charge is their sum, the groups that are uncharged below or above their $pK_a$, and the effects the model omits (modifications, cysteine oxidation, solvent exposure, charge–charge interactions).
- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2 (the Henderson–Hasselbalch equation, and a protein's overall charge and isoelectric point as the cumulative effect of its acidic and basic amino acids), <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>.
