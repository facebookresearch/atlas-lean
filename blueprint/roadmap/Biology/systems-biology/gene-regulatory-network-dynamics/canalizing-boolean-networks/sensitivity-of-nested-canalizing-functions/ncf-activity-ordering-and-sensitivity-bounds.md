# NCF activity ordering and sensitivity bounds

This page compares the influence of the layers of a Boolean nested canalizing function on its output, and asks how small and how large its average sensitivity can be for a given number of variables.

**Setting.** A Boolean function $f:\mathbb{F}_2^n \to \mathbb{F}_2$, $n \ge 2$, is *nested canalizing* (NCF) iff it can be written uniquely in layer form

$$f = M_1\Big(M_2\big(\cdots(M_{r-1}(M_r \oplus 1)\oplus 1)\cdots\big)\oplus 1\Big)\oplus b,\qquad M_i = \prod_{j=1}^{k_i}(x_{i_j}\oplus a_{i_j}),$$

where $a_{i_j}, b \in \mathbb{F}_2$, the extended monomials $M_i$ use disjoint variable sets partitioning $\{1,\ldots,n\}$, $k_i$ is the number of variables of $M_i$, $k_i \ge 1$ for $i<r$, $k_r \ge 2$, and $k_1 + \cdots + k_r = n$; $r$ is the number of layers, and the variables of $M_l$ form layer $l$, $1 \le l \le r$. The *activity* of variable $x_i$ is $A_i^f = 2^{-n}\#\{x : f(x) \ne f(x \oplus e_i)\}$, where $e_i$ is the $i$-th unit vector of $\mathbb{F}_2^n$ (so $x \oplus e_i$ is $x$ with its $i$-th bit flipped) and $\#$ counts elements, and the *average sensitivity* is $s^f = \sum_i A_i^f$. All variables in layer $l$ have the same activity, and $A^f_l$ denotes this common activity:

$$A^f_l = \frac{1}{2^{n-1}}\sum_{j=1}^{r-l+1}(-1)^{j-1}2^{\,n-\sum_{i=1}^{j+l-1}k_i}.$$

**Theorem.** For $n \ge 3$, $A^f_1 > A^f_2 > \cdots > A^f_r$ (outer layers are strictly more influential), and

$$\frac{n}{2^{n-1}} \le s^f < 2 - \frac{1}{2^{n-2}} .$$

In particular every NCF has average sensitivity below $2$, independently of $n$. (This does not place NCFs in the ordered regime of the annealed approximation, whose threshold is average sensitivity $1$: for $n=3$ with layers of sizes $(1,2)$, $s^f=5/4$.)

## Expansion

The alternating sums decrease in $l$, giving the strict ordering. The lower bound $n/2^{n-1}$ is attained by a single layer ($r=1$, an extended monomial), while alternating layers of size one give $s^f\to4/3$ (Lemma 5.3(1) of the source), so they do not approach the upper bound.

## Sources

- Yuan Li, John O. Adeyeye, David Murrugarra, Boris Aguilar and Reinhard Laubenbacher, "Boolean nested canalizing functions: A comprehensive analysis", Theoretical Computer Science 481 (2013), 24–36, <https://doi.org/10.1016/j.tcs.2013.02.020>; numbering as in arXiv:1204.5203: Corollary 5.1.
