# Success probability of FastCut

At an internal FastCut node with $n$ super-vertices, a fixed minimum cut survives random contraction to $t = \lceil 1 + n/\sqrt{2}\,\rceil$ super-vertices with probability at least $1/2$. Consequently, for a recursion tree of depth at most $d$, FastCut returns a minimum cut with probability at least $2/(d + 30)$; since the depth is $O(\log n)$, the success probability is $\Omega(1/\log n)$.

## Proof sketch

The contraction bound for an internal branch is $t(t-1)/(n(n-1)) \ge 1/2$. At a leaf with at most six vertices, contraction to two preserves a fixed minimum cut with probability at least $1/15$. The two branches at each internal node are independent. Thus a lower bound for the probability that the cut appears at a leaf of a tree of depth at most $d$ is $p_d$, where $p_0=1/15$ and $p_{j+1}=p_j-p_j^2/4$. For $z_j=4/p_j-1$, this gives $z_0=59$ and $z_{j+1}=z_j+1+1/z_j$, so $z_d\le 59+2d$ and $p_d\ge 2/(d+30)$.

## Depends on

- [The Karger-Stein FastCut recursion](fast-cut-recursion.md)

## Proof depends on

- [Each minimum cut survives with probability at least $2/(n(n-1))$](../karger-s-algorithm/survive-prob-ge.md)

## Remarks

The source's claims beyond the statement above. Karger and Stein bound the probability that the recursion finds a given minimum cut, in the sense that this cut is the cut of one of the leaves of the recursion tree, and note that once the algorithm finds any minimum cut it outputs some minimum cut (Section 4, the paragraph before Lemma 4.3 and the proof of Lemma 4.3).

## Sources

- D. R. Karger and C. Stein, "A New Approach to the Minimum Cut Problem", Journal of the ACM 43(4), 1996, Section 4, Lemma 4.3 and its proof.
