# Input conductance of a passive branch

For a positive input resistance $R_{\mathrm{in}}$, the steady input conductance
is $G_{\mathrm{in}}=1/R_{\mathrm{in}}$. Consider a uniform passive cylinder of
radius $a>0$, with specific membrane resistance $R_M>0$ and axial resistivity
$R_A>0$. Write $\lambda$ for its space constant and $r$ for its axial resistance
per unit length. The input conductance at the proximal end depends on how the
branch terminates:

- For a semi-infinite branch, use the reciprocal of the characteristic resistance,

    $$
    G_\infty=\frac{1}{\lambda r}=\sqrt{\frac{2\pi^2}{R_A R_M}}\,a^{3/2}.
    $$

- For a branch of physical length $\ell>0$ with the opposite end sealed, use the
  zero-frequency input admittance at the driven end, with $L=\ell/\lambda$:

    $$
    G_{\mathrm{sealed}}(L)=G_\infty\tanh L.
    $$

## Depends on

- [Passive cable equation on a dendritic tree](passive-cable-tree.md): the parameters of one cylinder.
- [Characteristic resistance of a passive cable](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/char-resistance.md)

## Sources

- M. London, C. Meunier and I. Segev, [*Signal Transfer in Passive Dendrites with Nonuniform Membrane Conductance*](https://pmc.ncbi.nlm.nih.gov/articles/PMC6783038/#T1), Journal of Neuroscience 19 (1999), Table 1, entries for input resistance, input conductance and the semi-infinite cylinder.
- J. R. Davis et al., [*C*](https://pmc.ncbi.nlm.nih.gov/articles/PMC7163932/#Fig4), Encyclopedia of Neuroscience (2009), entry on cable theory, formula for $G_\infty$ immediately after Fig. 2.
- K. H. Pettersen, H. Lindén, T. Tetzlaff and G. T. Einevoll, [*Power Laws from Linear Neuronal Cable Theory: Power Spectral Densities of the Soma Potential, Soma Membrane Current and Single-Neuron Contribution to the EEG*](https://pmc.ncbi.nlm.nih.gov/articles/PMC4230751/#s2b1), PLOS Computational Biology 10 (2014), e1003928, input current to voltage ratio and equation (14) for the sealed distal segment, specialized to $W=0$, $q=1$ in the notation following (4) and (6).
