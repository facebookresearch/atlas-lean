# Lloyd iteration with least-index tie-breaking

Let $n,d,k$ be positive integers and let $x_1,\ldots,x_n$ be points in $\mathbb R^d$.
Indices distinguish observations even when their values coincide. The labels are
$0,\ldots,k-1$; $k=1$ and $k\ge n$ are allowed.

Starting from any centres $c_0(j)\in\mathbb R^d$, define the assignment $a_t$ and
then the next centres for each $t\in\mathbb N$, starting at $t=0$:

1. For each $i$, take $a_t(i)$ to be the **least** label $j$ minimizing
   $\tfrac12\lVert x_i-c_t(j)\rVert^2$, even if another minimizer was the previous label.
2. For each $j$, let $S_t(j)=\{i:a_t(i)=j\}$. If this set is nonempty, $c_{t+1}(j)$
   is the centroid of the observations indexed by $S_t(j)$. Otherwise set
   $c_{t+1}(j)=c_t(j)$.

The iteration is written as a sequence, continuing the same steps past the first
unchanged assignment rather than stopping there.

## Depends on

- [Nearest-center assignment](k-means-clustering/nearest.md)
- [Centroid](k-means-clustering/centroid.md)

## Sources

- D. J. C. MacKay, [*Information Theory, Inference, and Learning Algorithms*](https://www.inference.org.uk/itprnn/book.pdf),
  Cambridge University Press, fourth printing, version 7.2 (2005), §20.1, pp. 285–286,
  (20.2) and Algorithm 20.2 (not read; unverified): the squared-distance choice, initialization, both steps,
  tie rule and empty clusters. The algorithm stops at the first unchanged assignment;
  continuing the sequence past it is this page's convention.
- J. Hopcroft and R. Kannan, [*Foundations of Data Science*](https://www.cs.cornell.edu/courses/cs4850/2014sp/book.pdf),
  draft dated 26 November 2013, §8.2, pp. 262–263: background on the two steps
  and their effect on the cost, not a specification of either convention.
