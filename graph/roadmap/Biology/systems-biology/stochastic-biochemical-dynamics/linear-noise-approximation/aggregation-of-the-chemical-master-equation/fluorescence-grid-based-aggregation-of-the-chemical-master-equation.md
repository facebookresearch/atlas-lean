# Fluorescence grid based aggregation of the chemical master equation

Consider a gene that switches among $G$ phases (for the epigenetically phase-varying *agn43* gene of *E. coli*, $G=5$: fully methylated, hemimethylated, unmethylated, unmethylated with OxyR bound, and Off), producing protein at phase-dependent rates and with protein diluted by cell division at rate $\gamma$. Order the configurations (protein number $x$, phase) as consecutive blocks of $G$ entries for $x=0,1,2,\dots$. The configuration probabilities satisfy the chemical master equation $\dot P=AP$ with block-tridiagonal generator

$$
A=\begin{pmatrix}K-B&\gamma I&0&\cdots\\ B&K-B-\gamma I&2\gamma I&\\ 0&B&K-B-2\gamma I&3\gamma I\\ \vdots&&\ddots&\ddots\end{pmatrix},
$$

where $K$ is the phase-switching rate matrix and $B=\operatorname{diag}(\beta_{\mathrm{phase}})$ holds the protein production rates. The algebraic conservation condition is that each column of $K$ sums to zero. For a Markov model its off-diagonal entries must also be nonnegative.

**Aggregation.** Lump the protein numbers into consecutive groups of sizes $m_1,m_2,\dots$ (keeping phases separate) with aggregation operator $E$ (block row sums) and disaggregation operator $F$ (uniform redistribution, weight $1/m_i$ within group $i$). The approximate aggregated chain $\dot P_a=EAFP_a$, $P_a(0)=EP(0)$, has generator

$$
EAF=\begin{pmatrix}K-\tfrac1{m_1}B&0&\cdots\\ \tfrac1{m_1}B&K-\tfrac1{m_2}B&\\ 0&\tfrac1{m_2}B&\ddots\end{pmatrix}+\begin{pmatrix}0&\tfrac{\gamma m_1}{m_2}I&0&\cdots\\ 0&-\tfrac{\gamma m_1}{m_2}I&\tfrac{\gamma(m_1+m_2)}{m_3}I&\\ 0&0&-\tfrac{\gamma(m_1+m_2)}{m_3}I&\ddots\end{pmatrix}.
$$

**Fluorescence grid based aggregation (FGBA).** Let fluorescence be proportional to protein number with unknown ratio $\mu>0$, let $\Delta_1,\Delta_2,\dots$ be the bin widths of the experimental fluorescence histogram, and let $B_f$ be $B$ with each rate replaced by its fluorescence-based counterpart $\beta_f=\mu\beta$. For positive integer group sizes chosen so that $\mu m_i\simeq\Delta_i$, form $A_f$ from $EAF$ by replacing $B/m_i$ with $B_f/\Delta_i$ and $(m_1+\dots+m_{i-1})/m_i$ with $(\Delta_1+\dots+\Delta_{i-1})/\Delta_i$. The empty sum for the first bin is zero. These substitutions are exact when $\mu m_i=\Delta_i$ for all $i$, but need not be exact for rounded group sizes.

**Fluorescence master equation.** The model takes the widths and fluorescence rates directly, without $\mu$ or the $m_i$. For a finite set of $G$ phases, real coefficients and prescribed real initial weights $q_0$ indexed by bin and phase, a real trajectory $P_f$ on these indices is a solution precisely when:

- Every $\Delta_i$ is positive, each phase's fluorescence production rate and the loss rate $\gamma$ are nonnegative, and $K$ has zero column sums and nonnegative off-diagonal entries.
- $P_f(0)=q_0$ and $\dot P_f(t)=A_fP_f(t)$ componentwise for every $t\ge 0$, with a right derivative at zero. For initial count probabilities $P(0)$ the aggregated initial data are $q_0=EP(0)$.
- At each $t\ge 0$, all entries $P_f(t)_{i,g}$ are nonnegative and their sum over all bins $i\ge 1$ and phases $g$ is one. In particular an empty phase set admits no solution.

The $i$-th block gives the joint probabilities of bin $i$ and the individual phases. The model's histogram height for that bin is their sum $\sum_g P_f(t)_{i,g}$.

## Expansion

The aggregation is linear and partitions the count states without merging phases. It need not be lumpable: $P_a$ generally approximates $EP$ even under exact calibration. The uniform redistribution in $F$ is a separate approximation from rounding the bin sizes. In fluorescence units each bin has $G$ entries, and summing over phases makes the model comparable with flow cytometry data bin by bin.

## Sources

- A. Mirtabatabaei, F. Bullo, M. Khammash, "Flow Cytometry Based State Aggregation of a Stochastic Model of Protein Expression", Section 3 (Theorem 3.1, Proposition 3.2). <https://doi.org/10.48550/arXiv.1104.1803>
