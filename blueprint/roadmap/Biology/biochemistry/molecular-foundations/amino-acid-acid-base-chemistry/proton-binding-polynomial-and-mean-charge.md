# Proton binding polynomial and mean charge

A molecule with $N$ dissociable protons and macroscopic stepwise acid constants $K_1,\dots,K_N$ is an Adair system with the hydrogen ion as ligand. This page fixes that parametrization and the charge offset $z_0$, so that the mean charge at $h=10^{-\mathrm{pH}}$ is $Z(\mathrm{pH})=z_0+\langle i\rangle(h)$: an average over protonation states that need not be an integer.

**Definition.** Let a molecule M have $N\ge1$ dissociable protons, and let $\mathrm H_i\mathrm M$ ($i=0,\dots,N$) denote all species carrying exactly $i$ of them, summed over which groups carry them; $\mathrm H_i\mathrm M$ has charge $z_0+i$, where the integer $z_0$ is the charge of the fully deprotonated species. Let $K_1,\dots,K_N>0$ (in M) be the macroscopic stepwise acid dissociation constants, $K_j$ belonging to the $j$-th proton lost from the fully protonated species, so that at equilibrium, with ideal activities and $h>0$,

$$h\,[\mathrm H_{N-j}\mathrm M]=K_j\,[\mathrm H_{N-j+1}\mathrm M]\qquad(j=1,\dots,N),$$

and write $pK_j=-\log_{10}K_j$. The **proton parametrization** of M is its [Adair binding polynomial](../cooperativity-and-allostery/adair-binding-polynomial.md) $P(x)=\sum_{i=0}^N\beta_ix^i$ with ligand $X=\mathrm H^+$, free ligand concentration $x=h$, and overall association constants

$$\beta_0=1,\qquad \beta_i=\bigl(K_NK_{N-1}\cdots K_{N-i+1}\bigr)^{-1}\quad(1\le i\le N),$$

in M$^{-i}$; its species fractions $p_i(h)$ and mean number of bound ligands $\langle i\rangle(h)$ are those of that page. The **mean charge** of M is

$$Z(\mathrm{pH})=z_0+\langle i\rangle\!\left(10^{-\mathrm{pH}}\right).$$

$Z$ is the charge per molecule averaged over the ensemble at a given pH. A **dominant protonation state** at that pH is an $\mathrm H_i\mathrm M$ with the largest fraction $p_i$; its charge $z_0+i$ is an integer and in general differs from $Z$. Neither is a microscopic statement: the macroscopic constants do not say which group carries a proton within $\mathrm H_i\mathrm M$.

## Context

For an amino acid with a neutral side chain, $N=2$ and $z_0=-1$ (cation, zwitterion, anion), with $pK_1=pK_{\alpha\text{-COOH}}$ and $pK_2=pK_{\alpha\text{-NH}_3^+}$ from the [dataset](ionization-constants-of-the-free-standard-amino-acids.md); with an ionizable side chain, $N=3$, and $z_0=-2$ for Asp, Glu, Cys and Tyr and $z_0=-1$ for Lys, Arg and His, with $pK_1<pK_2<pK_3$ the three tabulated constants in increasing order. Undergraduate to graduate biochemistry. The binding-polynomial form treats a titration as ligand binding, so the identities proved for binding curves (mean occupancy as a logarithmic derivative, slope as a variance) apply to charge as a function of pH. The same mean charge, for groups that ionize independently, is the familiar sum of Henderson–Hasselbalch terms ([independent ionizable groups](mean-charge-of-independent-ionizable-groups.md)).

## Depends on

- [Adair binding polynomial and fractional saturation](../cooperativity-and-allostery/adair-binding-polynomial.md)

## Proof depends on

None.

## Expansion

This page is a definition. The equilibrium relations give, by induction on $i$, $[\mathrm H_i\mathrm M]=\beta_ih^i[\mathrm M]$ with $\mathrm M=\mathrm H_0\mathrm M$, which is the Adair relation with these $\beta_i$ (and $\beta_N>0$). Positivity of all $K_j$ makes every $\beta_i$ positive, so every $p_i>0$, $0<\langle i\rangle<N$ and $z_0<Z<z_0+N$ for every real pH. For a neutral-side-chain amino acid, $P(h)=1+h/K_2+h^2/(K_1K_2)$, whose three terms are the anion, the zwitterion and the cation.

## Sources

- J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2: the species $\mathrm H_2\mathrm A^+$, HA (zwitterion) and $\mathrm A^-$ of alanine with $pK_{a1}=2.34$ and $pK_{a2}=9.69$, and the titration curve over these species, <https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points>; Section 26.1, Table 26.1, the constants of the twenty amino acids, <https://openstax.org/books/organic-chemistry/pages/26-1-structures-of-amino-acids>.
- L. P. Kozlowski, "IPC – Isoelectric Point Calculator", *Biology Direct* 11 (2016), 55, <https://doi.org/10.1186/s13062-016-0159-9>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5075173/>, Methods, first subsection (net charge of a polypeptide as a function of buffer pH; computed charges are approximations because modifications, burial and charge interactions shift real charges).
