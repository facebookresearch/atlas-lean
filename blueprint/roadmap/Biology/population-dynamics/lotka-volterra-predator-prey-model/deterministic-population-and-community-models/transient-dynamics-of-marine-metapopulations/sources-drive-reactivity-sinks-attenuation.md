# Sources drive reactivity, sinks attenuation

This page concerns metapopulations in which adults on some patches never move while larvae disperse. It asks what the source or sink status of those patches says about whether the total population can initially grow or initially decline.

**Setting.** A linear metapopulation model $x'=Ax$ on $n$ habitat patches has $A=F-V$. Here $F\ge0$ holds births (larvae produced on patch $j$ and settling on patch $i$), and $V$ is a nonsingular M-matrix holding deaths and adult movement. Since abundances are nonnegative, total population size is measured by the $\ell_1$ norm $\|x\|_1=\sum_ix_i$. The **reactivity** $\bar\sigma$ and **attenuation** $\underline\sigma$ are the maximal and minimal initial relative growth rates $\frac1{\|x\|}\frac{d\|x\|}{dt}\big|_{t=0}$ over nonzero initial states, with $\|\cdot\|=\|\cdot\|_1$. The system is **$\ell_1$-reactive** if $\bar\sigma>0$ and **attenuating** if $\underline\sigma<0$. Let $K=FV^{-1}=[k_{ij}]$ be the next-generation matrix, $\mathcal R_0=\rho(K)$ its spectral radius, and $R_j=\sum_ik_{ij}$ the lifetime number of offspring of an individual starting on patch $j$. Patch $j$ is a **source** if $R_j>1$ and a **sink** if $R_j<1$. In the block form of $V$ below, $0\le k\le n-1$, $V_{11}$ is the upper-left $k\times k$ block, $V_{21}$ is the $(n-k)\times k$ block below it, and $D=\operatorname{diag}(d_{k+1},\dots,d_n)$ is the diagonal matrix with entries $d_{k+1},\dots,d_n$.

**Proposition.** Suppose $V=\begin{pmatrix}V_{11}&0\\V_{21}&D\end{pmatrix}$ with $D=\operatorname{diag}(d_{k+1},\dots,d_n)>0$, i.e. individuals on patches $k+1,\dots,n$ do not migrate as adults. Then the system is $\ell_1$-reactive if some such patch is a source, and attenuating if some such patch is a sink.

## Expansion

A metapopulation can therefore be asymptotically declining ($\mathcal R_0<1$) yet transiently growing after a disturbance that leaves individuals on a source patch. It can also be asymptotically growing yet transiently collapsing from a sink.

## Sources

- Peter D. Harrington, Mark A. Lewis, P. van den Driessche, "A framework for studying transients in marine metapopulations", arXiv:2103.09747 (2021), Section 5 (corollaries of the lemma relating $\lambda_j$ and $R_j$), <https://doi.org/10.48550/arXiv.2103.09747>.
