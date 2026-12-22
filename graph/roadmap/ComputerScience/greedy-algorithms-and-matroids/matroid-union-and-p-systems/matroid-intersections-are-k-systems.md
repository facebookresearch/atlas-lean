# Intersections of k matroids are k-systems

Let $E$ be a finite set and let $k\ge1$ be an integer. For any $k$ matroids on the ambient type, the subsets of $E$ independent in every matroid form a $k$-system on $E$; in particular, each matroid on $E$ gives a $1$-system. For any family $\mathcal I$ of subsets of $E$ containing $\varnothing$ and closed under subsets, and any integer $p\ge1$, $\mathcal I$ is a $p$-system on $E$ if and only if the following holds: for every $Y\subseteq E$ and every $A,I\in\mathcal I$ with $A,I\subseteq Y$, if $A\cup\{e\}\notin\mathcal I$ for every $e\in Y\setminus A$, then $|I|\le p|A|$.

## Sources

- T. A. Jenkyns, "The Efficacy of the Greedy Algorithm", Proceedings of the 7th Southeastern Conference on Combinatorics, Graph Theory and Computing, 1976.
- G. Călinescu, C. Chekuri, M. Pál and J. Vondrák, "Maximizing a Monotone Submodular Function Subject to a Matroid Constraint", SIAM Journal on Computing 40(6), 2011.

Călinescu et al., Appendix B, p. 1762 (citing Jenkyns 1976 as [25]), assume every matroid has ground set $E$; the version restricting arbitrary matroids to subsets of $E$ is derived here.
