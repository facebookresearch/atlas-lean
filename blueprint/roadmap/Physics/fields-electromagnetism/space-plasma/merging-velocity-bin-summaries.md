# Merging velocity-bin pressure summaries

Two groups of bins can each have zero internal pressure yet give positive pressure when combined. Combining their centered moments requires the difference between their bulk velocities as well as their two pressure contributions.

For a finite list of velocity bins of one species at one position and time, form its pressure summary. Define a binary merge on summaries as follows. The empty state is a two-sided identity. For two nonempty summaries $(W_A,u_A,S_A)$ and $(W_B,u_B,S_B)$ put $W=W_A+W_B>0$ and $d=u_B-u_A$. Return $(W,u,S)$ with

$$
u=u_A+\frac{W_B}{W}d,\qquad S_{ij}=S_{A,ij}+S_{B,ij}+\frac{W_A W_B}{W}d_i d_j.
$$

For any two finite lists $A,B$ with nonnegative weights, merging their summaries returns exactly the summary of their concatenation. Thus, starting with the empty state and merging singleton bins computes the direct sums in one pass. Grouping the same bins in any binary reduction tree gives the same result in exact real arithmetic. No division is performed in an empty branch.

## Depends on

- [Pressure summary of finite velocity bins](finite-bin-pressure-summary.md)

## Proof depends on

- [Pressure summary of finite velocity bins](finite-bin-pressure-summary.md)

## Expansion

For two positive-weight blocks the new mean is $(W_Au_A+W_Bu_B)/W$. In each block, center first at its own mean and then at the new mean. The mixed terms vanish because the deviations from the block mean sum to zero when weighted. The two remaining shifts contribute $W_A(u_A-u)_i(u_A-u)_j+W_B(u_B-u)_i(u_B-u)_j=(W_AW_B/W)d_i d_j$. A zero-weight block contributes nothing. Induction on the tree now reduces each subtree to the direct summary of its bins. This proof says nothing about rounding error or the accuracy of the bins as measurements.

For example, merge weight $1$ at $(1,0,0)$ and weight $3$ at $(3,2,0)$. Both singleton matrices are zero. The merged mean is $(5/2,3/2,0)$, and $S_{11}=S_{12}=S_{21}=S_{22}=3$, with every other entry zero. Multiplication by the species mass gives the pressure tensor. Dropping the between-block term would incorrectly give zero.

## Sources

- Philippe Pébay, Timothy B. Terriberry, Hemanth Kolla and Janine Bennett, *Numerically stable, scalable formulas for parallel and online computation of higher-order multivariate central moments with arbitrary weights*, Computational Statistics 31 (2016), [open manuscript](https://www.osti.gov/servlets/purl/1427275), §3.3, Eqs. (3.26)–(3.28) in that manuscript. Use (3.27) at order two for a diagonal entry; for an off-diagonal entry apply (3.28) to the selected pair of coordinates with multi-index $(1,1)$.
