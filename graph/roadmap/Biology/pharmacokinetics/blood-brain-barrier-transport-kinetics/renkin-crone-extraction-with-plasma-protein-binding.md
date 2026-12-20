# Renkin–Crone extraction with plasma protein binding

Let $F>0$ be the plasma flow through a capillary of length $L>0$, and let $PS$ be its permeability–surface area product. Let $A\ge0$ be the protein concentration, $n\ge1$ the number of binding sites per protein molecule, and $K_D>0$ the dissociation constant. In the rapid-equilibrium model, use the total site concentration $nA$ in place of the unoccupied site concentration, giving $K_D C_b(x)=nA C_f(x)$ for the bound and free concentrations. In plug flow without back-flux, the total $C=C_f+C_b$ is continuous on $[0,L]$ and satisfies $F C'(x)=-(PS/L)C_f(x)$ for $0<x<L$.

With $f=(K_D/n)/(A+K_D/n)$, every such transit satisfies $C_f(x)=f C(x)$ and $C(x)=C(0)\exp(-f(PS/F)x/L)$ on $[0,L]$. A transit exists for every real inlet value $C(0)$. For $C(0)\ne0$ the single-pass extraction fraction is $E=1-C(L)/C(0)=1-\exp(-fPS/F)$. With $A=0$, $f=1$.

Along transits satisfying these hypotheses with nonzero inflow, $E/(fPS/F)\to1$ as $PS/F\to0^+$, including $E/(PS/F)\to1$ when $A=0$. For fixed $n,K_D,A$, $E\to1$ as $PS/F\to\infty$. If $PS>0$, the extractions at two distinct nonnegative protein concentrations $A_1,A_2$ determine $PS/F$ and $K_D/n$: any other parameters in the model giving the same two extractions have the same two ratios. At fixed $PS>0$, volume $V>0$, $L$ and binding parameters, $E$ is strictly increasing and concave in the positive transit time $V/F$.

The brain uptake index $\mathrm{BUI}$ is the test-to-reference radioactivity ratio in the brain divided by that in the injectate. If both injectate activities are nonzero, the same fraction $q\ne0$ of each tracer reaches the brain, and the brain extracts the respective fractions $E_{\mathrm{test}}$ and $E_{\mathrm{ref}}\ne0$ of what reaches it, then $E_{\mathrm{test}}=\mathrm{BUI}\,E_{\mathrm{ref}}$.

## Remarks

The source's claims beyond the statement above. Pardridge fits the extraction curve to measurements at several protein concentrations and uses cerebral blood flow for $F$ (Section 11.2, Eq. (4)); the plug-flow model above instead uses plasma flow. Section 11.2 and Table 5 report higher estimated in-vivo dissociation constants for some protein-bound solutes, for example about $2520$ versus $53\,\mu\mathrm{M}$ for testosterone on bovine albumin. The review interprets this as evidence for enhanced dissociation and argues against a dissociation-limited model from the measured $PS/F$ range of $0.14$ to $1.35$. Section 11.4.1 describes the carotid bolus assay and its reference tracer.

## Sources

- W. M. Pardridge, "A historical review of brain drug delivery", *Pharmaceutics* 14(6) (2022) 1283, Section 11.2 ("Free Drug in Plasma In Vivo and Role of Plasma Protein Binding", Equation (4), Table 5) and Section 11.4.1 ("Brain Uptake Index Method"), <https://doi.org/10.3390/pharmaceutics14061283> (PMC9229021).
