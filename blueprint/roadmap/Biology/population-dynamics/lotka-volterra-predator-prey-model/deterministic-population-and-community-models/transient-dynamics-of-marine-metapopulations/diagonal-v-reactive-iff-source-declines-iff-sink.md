# Diagonal V: reactive iff source, declines iff sink

This page concerns metapopulations in which no adult moves between patches, so births alone link the patches. It asks how the reactivity and attenuation of the total population follow from the sources and sinks among the patches.

**Setting.** A linear metapopulation model $x'=Ax$ on $n$ habitat patches has $A=F-V$. Here $F\ge0$ holds births (larvae produced on patch $j$ and settling on patch $i$), and $V$ is a nonsingular M-matrix holding deaths and adult movement. Since abundances are nonnegative, total population size is measured by the $\ell_1$ norm $\|x\|_1=\sum_ix_i$. The **reactivity** $\bar\sigma$ and **attenuation** $\underline\sigma$ are the maximal and minimal initial relative growth rates $\frac1{\|x\|}\frac{d\|x\|}{dt}\big|_{t=0}$ over nonzero initial states, with $\|\cdot\|=\|\cdot\|_1$. The system is **reactive** if $\bar\sigma>0$ and **attenuating** if $\underline\sigma<0$. Let $K=FV^{-1}=[k_{ij}]$ be the next-generation matrix and $R_j=\sum_ik_{ij}$ the lifetime number of offspring of an individual starting on patch $j$. Patch $j$ is a **source** if $R_j>1$ and a **sink** if $R_j<1$.

**Proposition.** If $V$ is diagonal, the system is reactive iff $\max_jR_j>1$ and attenuating iff $\min_jR_j<1$.

## Sources

- Peter D. Harrington, Mark A. Lewis, P. van den Driessche, "A framework for studying transients in marine metapopulations", arXiv:2103.09747 (2021), Section 5 (corollary for diagonal $V$), <https://doi.org/10.48550/arXiv.2103.09747>.
