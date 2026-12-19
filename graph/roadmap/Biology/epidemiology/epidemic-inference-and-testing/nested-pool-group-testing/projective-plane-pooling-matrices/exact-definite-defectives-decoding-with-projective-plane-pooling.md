# Exact definite-defectives decoding with projective-plane pooling matrices

**Setting.** $M$ samples, each infected or not, are assigned to $N$ pools by a binary **pooling matrix** $H\in\{0,1\}^{N\times M}$ ($H_{ij}=1$ if sample $j$ goes into pool $i$); in the noiseless model a pool tests positive iff it contains at least one positive sample. The **definite defectives (DD)** decoder (i) declares negative every sample lying in some negative pool, then (ii) declares positive every sample that is the only not-yet-cleared sample in some positive pool; all other samples are "undecoded". With correct test results DD makes no false positive: step (i) only clears true negatives and step (ii) only flags true positives. The two-stage DD2 protocol retests undecoded samples individually.

**PPoL construction.** Let $m$ be a natural number, $p=m^2+m+1$, and $D_0=\{a_0,\dots,a_m\}\subset\mathbb Z_p$ a perfect difference set (every nonzero residue is a difference $a_i-a_j$ in exactly one way); one exists for every prime power $m$, by [Singer's theorem](../../../../../Combinatorics/additive-combinatorics/sidon-sets-difference-sets/singer-cyclic-difference-set-exists.md). Call its translates $D_\ell=D_0+\ell$ lines and the elements of $\mathbb Z_p$ points. For every $m$, each line has $m+1$ points, each point lies on exactly $m+1$ lines, two distinct lines meet in exactly one point, and two distinct points lie on exactly one line; for $m\ge 2$ the lines are those of a finite projective plane of order $m$. Fix $1\le d_1\le m+1$. Delete the $m+1$ lines through the point $0$; the remaining $m^2$ lines are the samples. Choose $d_1$ of the deleted lines and take as pools the points other than $0$ on them; these lines meet only at $0$, so this gives a $d_1m\times m^2$ matrix $H$. A sample goes into a pool exactly when the sample's line contains the pool's point.

**Proposition (degrees and intersections).** Every sample is in exactly $d_1$ pools and every pool contains exactly $m$ samples. Any two columns (samples) of $H$ share at most one pool, and any two rows (pools) share at most one sample; equivalently the bipartite pool–sample graph has girth at least $6$.

**Theorem (exact decoding).** In the noiseless setting, if the number of positive samples is at most $d_1-1$, the DD decoder correctly classifies every sample with the $d_1m$ pooled tests alone (no second stage).

## Remarks

The source's claims beyond the statement above. In Lin et al.'s noiseless DD2 simulations, the design with the smallest expected number of tests relative to individual testing varied with prevalence. One PPoL design with three pools per sample had lower expected relative cost than the Reed–Solomon P-BEST design throughout the tested range up to $5\%$ (Introduction, findings (i) and (v), and Section VI-A, Fig. 11).

## Expansion

Each remaining line meets each deleted line through $0$ in exactly one point, which gives the degrees. Two distinct lines meet in exactly one point and two distinct points lie on exactly one line, so two samples share at most one pool and a $4$-cycle would force two lines to share two points. For exact decoding, take a negative sample: its $d_1$ pools could each be made positive only by a distinct positive sample (two samples share at most one pool), and there are at most $d_1-1$ positives, so one of its pools is negative and step (i) clears it. A positive sample has at most $d_1-2$ other positives meeting its $d_1$ pools, so one of its pools contains no other positive; once negatives are cleared it is the only remaining sample there and step (ii) flags it.

## Sources

- Y.-J. Lin, C.-H. Yu, T.-H. Liu, C.-S. Chang and W.-T. Chen, "Constructions and Comparisons of Pooling Matrices for Pooled Testing of COVID-19", *IEEE Transactions on Network Science and Engineering* 9(2) (2022), 467–480, <https://doi.org/10.1109/TNSE.2021.3121709> (PMC9014483). Section II-B, Proposition 1 and Algorithms 1 and 2 (DD and DD2); Sections IV-A and IV-B (perfect difference sets, Algorithm 3 and the PPoL results); Introduction, findings (i) and (v), and Section VI-A, Fig. 11 (simulations).
