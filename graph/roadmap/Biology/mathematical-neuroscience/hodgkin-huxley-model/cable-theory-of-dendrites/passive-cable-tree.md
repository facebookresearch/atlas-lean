# Passive cable equation on a dendritic tree

Take a finite tree rooted at the soma, with one edge (the trunk) leaving the root.
Each edge $i$ is a cylinder of diameter $d_i>0$ and length $\ell_i>0$. Its coordinate
$x$ runs from $0$ at the end nearer the soma to $\ell_i$ at the other end.
The specific membrane resistance $R_M$, axial resistivity $R_A$ and specific membrane
capacitance $C_M$ are positive and common to the branches. Write

$$
\tau=R_M C_M,\qquad \lambda_i=\sqrt{\frac{d_i R_M}{4R_A}},\qquad
r_i=\frac{4R_A}{\pi d_i^2}
$$

for the membrane time constant, space constant and axial resistance per unit length,
respectively. To measure electrotonic distance from the soma to a point, follow the
path to it and add $s_i/\lambda_i$ for each length $s_i$ traversed on edge $i$.
A whole edge contributes $L_i=\ell_i/\lambda_i$.

With input confined to the soma, the model imposes the following conditions on the
voltage $V_i(x,t)$ relative to rest at time $t>0$:

- On each branch, for $0\le x\le\ell_i$, use the classical cable equation with
  derivatives taken on that branch:

    $$
    \tau\,\partial_t V_i=\lambda_i^2\,\partial_x^2 V_i-V_i.
    $$

- At the far end of a parent $p$ with nonempty set of daughters $D$, the voltage is
  continuous and axial current is conserved:

    $$
    V_p(\ell_p,t)=V_j(0,t)\quad(j\in D),\qquad
    \frac{\partial_x V_p(\ell_p,t)}{r_p}
    =\sum_{j\in D}\frac{\partial_x V_j(0,t)}{r_j}.
    $$

- A sealed terminal on edge $i$ imposes $\partial_x V_i(\ell_i,t)=0$.

The initial voltage, the drive at the root and the choice of terminal conditions
are separate data.

## Depends on

- [Rooted tree given by parent pointers](../../../cancer-genomics/tumour-phylogenies-and-copy-number-evolution/rooted-tree.md)
- [Leaf of a rooted tree](../../../cancer-genomics/tumour-phylogenies-and-copy-number-evolution/is-leaf.md)
- [Classical solution of the passive cable equation on a finite cable](../../time-dependent-passive-cable-equation/is-cable-solution.md)

## Sources

- Q. Caudron, S. R. Donnelly, S. P. C. Brand and Y. Timofeeva, [*Computational Convergence of the Path Integral for Real Dendritic Morphologies*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3652791/#sec2), Journal of Mathematical Neuroscience 2 (2012), 11, §2, equations (1)–(4) and the junction and terminal conditions immediately following (4); paragraph after (6) for scaling the lengths along a path. Their $a_i$ is the diameter.
- M. London, C. Meunier and I. Segev, [*Signal Transfer in Passive Dendrites with Nonuniform Membrane Conductance*](https://pmc.ncbi.nlm.nih.gov/articles/PMC6783038/#T1), Journal of Neuroscience 19 (1999), equation (1) and Table 1, uniform case (voltage reference and electrotonic coordinates).
- J. R. Davis et al., [*C*](https://pmc.ncbi.nlm.nih.gov/articles/PMC7163932/#Sec32), Encyclopedia of Neuroscience (2009), entry on cable theory, Fig. 2(b) and the following discussion of the soma and sealed end; [second paragraph on the equivalent cylinder](https://pmc.ncbi.nlm.nih.gov/articles/PMC7163932/#Sec33) for the trunk and initial data.
