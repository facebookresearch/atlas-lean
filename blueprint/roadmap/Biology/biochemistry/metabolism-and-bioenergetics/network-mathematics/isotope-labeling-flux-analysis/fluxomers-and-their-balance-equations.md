# Fluxomers and their balance equations

A fluxomer is the rate at which one reaction carries specific labeled substrate atoms into its products; fluxes and isotopomer fractions are both expressible through fluxomers, and at metabolic and isotopic steady state each fluxomer leaving a pool is a rational function of the total fluxes times linear combinations of the fluxomers entering the pools it draws from.

**Setting.** A metabolic network with a $^{13}$C tracer is at metabolic and isotopic steady state. Each reaction consumes a fixed ordered set of atoms from its substrate pools, and enzymes do not discriminate between isotopomers of a metabolite, so within each pool the isotopomers are distributed over the outgoing fluxes in proportion to their fractional abundances. Every pool used in a ratio below has strictly positive total outflux, and an individual reaction's flux is positive whenever it is used as a denominator. These domain restrictions make the source's ratios well-defined; zero-outflux pools are not covered by these formulas.

**Definition.** For a reaction $i$ consuming $r$ atoms and a binary labeling pattern $\sigma\in\{0,1\}^r$ ($1$ labeled, $0$ unlabeled), the **fluxomer** $f_i(\sigma)$ is the rate at which reaction $i$ transfers substrate molecules whose consumed atoms carry the pattern $\sigma$ into products. A pattern with entries $x$ denotes the sum over both values at those positions; in particular the flux of reaction $i$ is $f_i=f_i(x\cdots x)=\sum_{\sigma}f_i(\sigma)$. The fractional abundance of an isotopomer of a pool equals the fraction of each outgoing flux carried by the corresponding fluxomers, for instance $B_{01}=f_5(01)/f_5$ for a pool $B$ with outflux $f_5$.

**Balance equations.** Collect the fluxes in $u\in\mathbb R^n$ and the fluxomers in $x\in\mathbb R^m$, so that $u=Ux$ for a fixed matrix $U$ that sums fluxomers. On the domain of the preceding positive-outflux restrictions, the source gives a two-pool fluxomer balance of the form

$$
x_k=g_k(u)\,(h_{1,k}^{\mathsf T}x)\,(h_{2,k}^{\mathsf T}x),
$$

where $g_k(u)$ is a rational function of the outgoing fluxes and the constant vectors $h_{1,k},h_{2,k}\in\mathbb R^m$ select the incoming labeling patterns determined by the atom transitions. For a fluxomer drawn from a single pool, the balance instead has one incoming factor,

$$
x_k=g_k(u)\,(h_k^{\mathsf T}x).
$$

The source writes the balances together as $x=g(u)\circ(H_1x)\circ(H_2x)$, with entrywise product $\circ$, without stating a separate single-pool convention. The componentwise formulas above retain its one-pool and two-pool expressions while keeping the single-pool constant factor $1$ distinct from a linear projection of $x$.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Derivation.* A balance on the molecules with a given labeling around a pool equates the incoming fluxomers to the outgoing ones; by the proportional-distribution assumption each outgoing fluxomer is the pool's isotopomer fraction times its flux, so it equals its flux divided by the pool's total outflux times the sum of incoming fluxomers with that labeling, for example $f_5(01)=\frac{f_5}{f_5+f_2}\bigl(f_1(01xx)+f_3(01)+f_{5r}(01)\bigr)$. A fluxomer drawing atoms from two pools is its flux times the product of the two pools' isotopomer fractions, each again a ratio of incoming fluxomers to outflux, as in $f_4(0001)=f_4\,C_{01}D_{00}$.

*Use.* Without recycle loops the equations can be solved downstream pool by pool without matrix inversion; with loops the source's iterative algorithm solves them. The source restricts to at most two source pools per reaction "without loss of generality"; the page states the two-pool form only.

## Sources

- O. Srour, J. D. Young and Y. C. Eldar, *Fluxomers: a new approach for $^{13}$C metabolic flux analysis*, BMC Systems Biology 5 (2011) 129, <https://doi.org/10.1186/1752-0509-5-129>, read in the published open-access version (PubMed Central PMC3750106): Methods, "Fluxomers overview" (Definition 1, Eqs. (1)–(2)) and "Fluxomer balance equations" (Eqs. (3)–(6)).
