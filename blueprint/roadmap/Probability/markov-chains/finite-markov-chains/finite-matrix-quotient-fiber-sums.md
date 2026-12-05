# Fiber sums of a finite matrix quotient

Let $S$ and $T$ be finite nonempty sets, let $\varphi:S\to T$ be surjective,
and put $V(x,a)=\mathbf 1_{\{\varphi(x)=a\}}$. For a real matrix $M$ on $S$,
a real matrix $\bar M$ on $T$ satisfying $MV=V\bar M$ exists exactly when
$\sum_{\varphi(y)=b}M(x,y)$ is constant in $x$ on each fiber $\varphi^{-1}(a)$,
for every $a,b\in T$. In that case $\bar M$ is unique and

$$\bar M(a,b)=\sum_{\varphi(y)=b}M(x,y)\qquad(\varphi(x)=a).$$

If $M$ is stochastic then so is $\bar M$. If $M$ is a rate matrix then so
is $\bar M$.

For a map that is not onto, the same result applies with $T$ replaced by
$I=\varphi(S)$. An intertwining matrix on all of $T$ must have zero entries
from $I$ to $T\setminus I$, and its $I\times I$ block is the quotient on $I$.
Its rows indexed by $T\setminus I$ are unconstrained by the intertwining.

## Depends on

- [Stochastic matrix](../kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Rate matrix](../finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)

## Proof

The $(x,b)$ entry of $MV$ is the sum over the fiber above $b$, while that of
$V\bar M$ is $\bar M(\varphi(x),b)$. This gives the criterion and fixes every
row when there are no empty fibers. The sum of a quotient row equals the sum
of the original row because the fibers partition $S$. For a stochastic matrix
every summand is nonnegative. For a rate matrix, the summands in a quotient
off-diagonal entry have $y\ne x$, so they are nonnegative; the diagonal is
then determined by the zero row sum. Also, multiplying the intertwining and
using associativity gives $M^nV=V\bar M^n$ by induction, including $n=0$.

An empty fiber has sum zero, and the right side of the entrywise equation
never selects a row indexed by an empty fiber. For example, send the only
state $x$ to $a$ in $\{a,b\}$. The original matrices $[1]$ and $[0]$ intertwine
with $\begin{psmallmatrix}1&0\\0&2\end{psmallmatrix}$ and
$\begin{psmallmatrix}0&0\\-1&1\end{psmallmatrix}$, respectively. Neither
extension is valid on both states. To extend a quotient to all of $T$, the
unused rows must be chosen separately to make a stochastic matrix or a rate
matrix, as appropriate.

## Sources

- J. P. Tian and D. Kannan, *Lumpability and Commutativity of Markov Processes*,
  Stochastic Analysis and Applications 24 (2006), 685–702,
  [§2, Theorems 2.3, 2.5 and 2.10](https://people.nmsu.edu/jtian/publications/2006-3.pdf).
  The paper uses nonempty partition blocks; the empty-fiber case follows from
  the same entrywise equation.
