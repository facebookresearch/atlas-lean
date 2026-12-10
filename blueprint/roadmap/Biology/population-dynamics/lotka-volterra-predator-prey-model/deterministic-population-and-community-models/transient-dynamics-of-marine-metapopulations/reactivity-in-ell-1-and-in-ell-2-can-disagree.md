# Reactivity in $\ell_1$ and in $\ell_2$ can disagree

This page compares two ways of measuring the initial growth of a linear metapopulation. One counts the total number of individuals ($\ell_1$ norm), and the other measures the Euclidean distance from zero ($\ell_2$ norm). The page asks whether they always agree on whether the system is reactive.

**Setting.** A linear metapopulation model $x'=Ax$ on $n$ habitat patches has state $x=(x_1,\dots,x_n)$, the abundances on the patches, and a real $n\times n$ matrix $A$. Total population size is measured by the $\ell_1$ norm $\|x\|_1=\sum_ix_i$ for nonnegative abundances. The Euclidean norm is $\|x\|_2=\sqrt{\sum_ix_i^2}$. The **reactivity** $\bar\sigma$ in a norm $\|\cdot\|$ is the maximal initial relative growth rate $\frac1{\|x\|}\frac{d\|x\|}{dt}\big|_{t=0}$ over nonzero initial states. A system is **reactive** in that norm if $\bar\sigma>0$. The two notions are $\ell_1$ reactivity, taken with $\|\cdot\|=\|\cdot\|_1$ over nonnegative states, and $\ell_2$ reactivity, taken with $\|\cdot\|=\|\cdot\|_2$.

**Proposition.** The two notions can disagree, so a system can be reactive in one norm and not in the other.

## Sources

- Peter D. Harrington, Mark A. Lewis, P. van den Driessche, "A framework for studying transients in marine metapopulations", arXiv:2103.09747 (2021), Section 2 (Examples 1 and 2), <https://doi.org/10.48550/arXiv.2103.09747>.
