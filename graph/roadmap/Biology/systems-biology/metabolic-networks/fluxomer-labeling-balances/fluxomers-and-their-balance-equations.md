# Fluxomers and their balance equations

A fluxomer is the rate at which one reaction carries specific labeled substrate atoms into its products. At metabolic and isotopic steady state, its balance uses the incoming fluxomers and total outflux of each substrate pool; for reactions drawing from two pools, the product formula assumes independent labeling of those pools.

**Setting.** A metabolic network with a $^{13}$C tracer is at metabolic and isotopic steady state. Each reaction consumes a fixed ordered set of atoms from its substrate pools, and enzymes do not discriminate between isotopomers of a metabolite, so within each pool the isotopomers are distributed over the outgoing fluxes in proportion to their fractional abundances. Every pool from which a reaction draws atoms has strictly positive total outflux (a domain restriction under which the source's ratios are defined).

**Definition.** For a reaction $i$ consuming $r$ atoms and a binary labeling pattern $\sigma\in\{0,1\}^r$ ($1$ labeled, $0$ unlabeled), the **fluxomer** $f_i(\sigma)$ is the rate at which reaction $i$ transfers substrate molecules whose consumed atoms carry the pattern $\sigma$ into products. A pattern with entries $x$ denotes the sum over both values at those positions; in particular the flux of reaction $i$ is $f_i=f_i(x\cdots x)=\sum_{\sigma}f_i(\sigma)$. The fractional abundance of an isotopomer of a pool equals the fraction of each outgoing flux carried by the corresponding fluxomers, for instance $B_{01}=f_5(01)/f_5$ for a pool $B$ with outflux $f_5$.

**Balance equations.** The **fluxomer balance system** consists of the following rows under the assumptions above. Collect the fluxes in $u\in\mathbb R^n$ and the fluxomers in $x\in\mathbb R^m$, so that $u=Ux$ for the fixed $0$–$1$ matrix $U$ that sums each reaction's fluxomers. For a pool $P$ write $\mathrm{out}_P(u)$ for the sum of the fluxes leaving $P$. For a reaction $i$ that consumes atoms from $P$ and a labeling $\tau$ of those atoms, write $\mathrm{in}_P(\tau)=h^{\mathsf T}x$ for the sum of the fluxomers of the reactions producing $P$ whose labeling, carried by their atom transitions onto the atoms of $P$ that reaction $i$ consumes, equals $\tau$ (their other atoms summed over); $h\in\{0,1\}^m$ is fixed by the atom transitions. Let $x_k=f_i(\sigma)$ be a fluxomer. If reaction $i$ draws its atoms from one pool $P$, then

$$
x_k=\frac{f_i}{\mathrm{out}_P(u)}\,\mathrm{in}_P(\sigma).
$$

If reaction $i$ draws its atoms from two pools $P_1$ and $P_2$, with $\sigma=(\sigma_1,\sigma_2)$ split accordingly, and the fraction of $f_i$ carrying $\sigma$ is the product of the two pools' isotopomer fractions (the labelings drawn from the two pools are independent, as the source assumes), then

$$
x_k=\frac{f_i}{\mathrm{out}_{P_1}(u)\,\mathrm{out}_{P_2}(u)}\,\mathrm{in}_{P_1}(\sigma_1)\,\mathrm{in}_{P_2}(\sigma_2).
$$

Here $f_i$ is a component of $u$, so each prefactor is a rational function $g_k(u)$ and each $\mathrm{in}_P$ is a linear form $h^{\mathsf T}x$. For two-pool reactions the balance equations are the rows of the source's Eq. (6), $x=g(u)\circ(H_1x)\circ(H_2x)$ with entrywise product $\circ$, where by its Eqs. (7)–(10) $g_k(u)=f_i/\bigl(\mathrm{out}_{P_1}(u)\,\mathrm{out}_{P_2}(u)\bigr)$ and the $k$-th rows of $H_1$, $H_2$ are the vectors $h$ of $\mathrm{in}_{P_1}(\sigma_1)$ and $\mathrm{in}_{P_2}(\sigma_2)$. The matching of labels is part of the definition here.

## Remarks

Background from the source, not part of the definition.

These forms follow the source's Eqs. (3)–(4) and its general matrix definitions (8)–(10).

The source's Eq. (7) states only that $x_j$ enters a source pool of a reaction producing $x_k$.

The source's example Eq. (5) prints the pool-C factor as $(f_1(xx01)+f_5(01))/f_4$, whereas its Eq. (2) gives $C_{ij}=f_4(xxij)/f_4=f_{5r}(ij)/f_{5r}$. The page uses the general balance and matrix definitions rather than adopting the printed pool-C denominator in that example.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Derivation, as in the source.* A balance on the molecules with a given labeling around a pool equates the incoming fluxomers to the outgoing ones, so the pool's isotopomer fraction is $\mathrm{in}_P(\sigma)/\mathrm{out}_P(u)$; by the proportional-distribution assumption each outgoing fluxomer is that fraction times its flux, for example $f_5(01)=\frac{f_5}{f_5+f_2}\bigl(f_1(01xx)+f_3(01)+f_{5r}(01)\bigr)$. A fluxomer drawing atoms from two pools is its flux times the product of the two pools' isotopomer fractions, each again a ratio of incoming fluxomers to outflux, as in $f_4(0001)=f_4\,C_{01}D_{00}$.

*Use.* Without recycle loops the equations can be solved downstream pool by pool without matrix inversion; with loops the source's iterative algorithm solves them. The source restricts to reactions drawing from at most two pools "without loss of generality"; the page states the one-pool and two-pool forms.

## Sources

- O. Srour, J. D. Young and Y. C. Eldar, *Fluxomers: a new approach for $^{13}$C metabolic flux analysis*, BMC Systems Biology 5 (2011) 129, <https://doi.org/10.1186/1752-0509-5-129>, published open-access version (PubMed Central PMC3750106): Methods, "Fluxomers overview" (Definition 1, Eqs. (1)–(2)), "Fluxomer balance equations" (Eqs. (3)–(4) and (6)) and "Constructing the system matrices" (Eqs. (7)–(10)).
