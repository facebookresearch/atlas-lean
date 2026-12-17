# A kinetic tournament can have exactly n − 1 root-winner changes

Among kinetic tournaments on $n\geq 1$ affine trajectories, the maximum possible number of changes of the root winner after time $t_0$ is $n-1$. The root follows the upper envelope, so the upper bound is the bound on changes between its pieces.

For equality, let $s_i=t_0+2^i$ for $1\leq i\leq n$, and use the tangent line $y_i(t)=2s_i t-s_i^2$ to $t\mapsto t^2$ at $t=s_i$. At time $s_i$, line $i$ exceeds line $j\ne i$ by $(s_i-s_j)^2>0$. Thus every line contributes its own piece after $t_0$. The crossing time of lines $i$ and $j$ is $(s_i+s_j)/2$, and the sums of two distinct powers of two are pairwise distinct, so this example meets the distinct-crossing assumption. There are $n$ pieces and $n-1$ changes, including the case $n=1$ with no change.

## Depends on

- [Kinetic tournament for affine trajectories](kinetic-tournament.md)

## Proof depends on

- [An upper envelope of affine functions has at most one piece per input](affine-upper-envelope-piece-bound.md)
- [Valid tournament certificates determine the subtree winners](kinetic-tournament-winner-invariant.md)
- [One kinetic tournament failure is repaired along one path](kinetic-tournament-path-repair.md): the invariant is maintained throughout the motion.

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §5, on the worst-case number of external events. <https://doi.org/10.1201/9781439863886-22>
- [*Computational Geometry*, ETH Zürich, autumn 2013, Chapter 12](https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf): Observation 12.3 and Lemma 12.5 bound the number of envelope pieces by $\lambda_1(n)=n$ for the negatives of the affine trajectories.
- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6), Lemma 1: each tangent to $y=t^2$ attains the maximum at some time. Here the tangent abscissae are chosen so that the tournament's crossing times are distinct.
