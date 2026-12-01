# Moment equations for nucleated polymerization with secondary pathways

For filaments that nucleate, elongate and shrink at both ends, fragment and catalyse secondary nucleation, the principal moment equations of the length distribution are a closed pair of ordinary differential equations for the number and mass concentrations of filaments, driven by the free monomer concentration and obtained by summing the master equation over lengths while neglecting a depolymerization contribution at the critical size.

**Definition.** As explicit page domains, the length indices and nucleus sizes $n_c,n_2$ are integers,
$2\le n_c\le n_2$, the rate constants are nonnegative, and the concentrations below are nonnegative with finite
number and mass sums wherever evaluated. The reduced moment pair is a separately specified approximation, not an
assertion that the exact moments of every master-equation solution satisfy it.
Let $f(t, j)$ be the concentration of filaments of length $j$ and $m(t)$ the free monomer concentration, with $f(t, j) = 0$ for all $j < n_c$, where $n_c \ge 2$ is the critical nucleus size (all chains shorter than $n_c$ are unstable). The master equation of nucleation, elongation and fragmentation kinetics is imposed for $j \ge n_c$, the range over which the source sums it,

$$\partial_t f(t, j) = 2m(t)k_+f(t, j-1) - 2m(t)k_+f(t, j) + 2k_{\mathrm{off}}f(t, j+1) - 2k_{\mathrm{off}}f(t, j) - k_-(j-1)f(t, j) + 2k_-\sum_{i=j+1}^\infty f(t, i) + k_2m(t)^{n_2}\sum_{i=n_c}^\infty i f(t, i)\,\delta_{j,n_2} + k_nm(t)^{n_c}\delta_{j,n_c},$$

with $\frac{d}{dt}m(t) = -\frac{d}{dt}\sum_{j=n_c}^\infty j\,f(t, j)$: elongation and depolymerization at both ends (rates $k_+$, $k_{\mathrm{off}}$), breakage at each of the $j - 1$ internal bonds (rate $k_-$), monomer-dependent secondary nucleation proportional to the total polymer concentration (rate constant $k_2$, nucleus size $n_2$) and primary nucleation (rate constant $k_n$). The filament number and mass concentrations are $P(t) = \sum_jf(t, j)$ and $M(t) = \sum_jj\,f(t, j)$. The principal moment equations of this model are

$$\frac{dP}{dt} = k_-\bigl[M(t) - (2n_c - 1)P(t)\bigr] + k_2m(t)^{n_2}M(t) + k_nm(t)^{n_c},$$

$$\frac{dM}{dt} = 2\Bigl[m(t)k_+ - k_{\mathrm{off}} - k_-\frac{n_c(n_c - 1)}{2}\Bigr]P(t) + n_2k_2m(t)^{n_2}M(t) + n_ck_nm(t)^{n_c},$$

obtained by taking the sum over $j$ from $n_c$ to $\infty$ on both sides of the master equation, with the contribution $\sim k_{\mathrm{off}}f(t, n_c)$ from the destruction of filaments by depolymerization neglected against the creation of new seeds by primary and secondary nucleation. This page takes $n_2 \ge n_c$, a condition the source does not state (it says only that $n_2$ can differ from $n_c$): if $n_2 < n_c$, the secondary-nucleation term acts at a length where $f \equiv 0$ is imposed, and the $k_2$ terms of the pair do not follow from the summation.

## Context

The filament number and mass concentrations are the principal experimentally accessible observables of filamentous aggregation, for example in amyloid formation; the source analyses the time evolution of this pair, in which filament number changes through fragmentation and nucleation, and builds self-consistent approximate solutions from it by a fixed-point scheme.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition: the moment pair is the source's reduced model, obtained under the stated neglect. The source states the neglect of the contribution $\sim k_{\mathrm{off}}f(t, n_c)$ in the text after the number equation; the mass equation is stated as found similarly, and its printed form contains no corresponding term.

A derivation on this page, which is not a settling source: summing the master equation exactly, under the page's condition $n_2 \ge n_c$ and the summability needed to exchange sums and derivatives, gives the same right-hand sides plus $-2k_{\mathrm{off}}f(t, n_c)$ in $dP/dt$ and $-2(n_c - 1)k_{\mathrm{off}}f(t, n_c)$ in $dM/dt$. A statement that the exact moments satisfy the pair under a stated regime, or that the neglected terms are small, would be a separate page. The source's self-consistent solutions, early-time linearization and higher-moment closure are further approximations and are not stated here.

Related main pages: the [nucleated polymerization models of prion strains](../../../systems-biology/nucleated-polymerization-models-of-prion-strains/README.md) are a moment-closed aggregate number and mass system with breakage and the return of sub-nucleus fragments to monomers, but with production and clearance and without secondary nucleation or end depolymerization; a different model, not a duplicate.

## Sources

- S. I. A. Cohen et al., "Nucleated polymerization with secondary pathways. I. Time evolution of the principal moments", *The Journal of Chemical Physics* 135(6) (2011), 065105, [doi.org](https://doi.org/10.1063/1.3608916); read in the accepted author manuscript deposited in PMC (Europe PMC manuscript EMS69692), tied to the published article by its DOI, [pmc.ncbi.nlm.nih.gov](https://pmc.ncbi.nlm.nih.gov/articles/PMC5017532/), with the equations read as MathML: Eqs. (2)–(7), the text after Eq. (2) on the condition $f(t, j) = 0$ for $j < n_c$, and the text after Eq. (6).
