# Reactivity in $\ell_2$ via the symmetric part of A

This page concerns the reactivity of a linear metapopulation model when population size is measured by the Euclidean ($\ell_2$) norm. It answers the question of how that reactivity is computed from the model matrix.

**Setting.** A linear metapopulation model $x'=Ax$ on $n$ habitat patches has state $x=(x_1,\dots,x_n)$ and a real $n\times n$ matrix $A$, with transpose $A^{\mathsf T}$. Here population size is measured by the $\ell_2$ norm $\|x\|_2=\sqrt{\sum_ix_i^2}$. The **reactivity** in a norm $\|\cdot\|$ is the maximal initial relative growth rate $\frac1{\|x\|}\frac{d\|x\|}{dt}\big|_{t=0}$ over nonzero initial states. With $\|\cdot\|=\|\cdot\|_2$, it is the **$\ell_2$ reactivity**. The **symmetric part** of $A$ is the matrix $\tfrac12(A+A^{\mathsf T})$.

**Proposition.** For the model above, the $\ell_2$ reactivity is the largest eigenvalue of the symmetric part $\tfrac12(A+A^{\mathsf T})$.

## Sources

- Peter D. Harrington, Mark A. Lewis, P. van den Driessche, "A framework for studying transients in marine metapopulations", arXiv:2103.09747 (2021), Section 2 ($\ell_2$ reactivity as the maximal eigenvalue of $(A+A^{\mathsf T})/2$), <https://doi.org/10.48550/arXiv.2103.09747>.
