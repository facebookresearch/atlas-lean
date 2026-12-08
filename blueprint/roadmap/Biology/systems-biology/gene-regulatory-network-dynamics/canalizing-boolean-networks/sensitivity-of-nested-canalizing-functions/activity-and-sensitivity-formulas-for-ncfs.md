# Activity and sensitivity formulas for NCFs

This page asks how strongly each input variable of a Boolean nested canalizing function influences its output, and how sensitive the whole function is to a flip of one random input bit, in terms of the sizes of the layers of its layer form.

**Setting.** A Boolean function $f:\mathbb{F}_2^n \to \mathbb{F}_2$, $n \ge 2$, is *nested canalizing* (NCF) iff it can be written uniquely in layer form

$$f = M_1\Big(M_2\big(\cdots(M_{r-1}(M_r \oplus 1)\oplus 1)\cdots\big)\oplus 1\Big)\oplus b,\qquad M_i = \prod_{j=1}^{k_i}(x_{i_j}\oplus a_{i_j}),$$

where $a_{i_j}, b \in \mathbb{F}_2$, the extended monomials $M_i$ use disjoint variable sets partitioning $\{1,\ldots,n\}$, $k_i$ is the number of variables of $M_i$, $k_i \ge 1$ for $i<r$, $k_r \ge 2$, and $k_1 + \cdots + k_r = n$; $r$ is the number of layers, and the variables of $M_l$ form layer $l$, $1 \le l \le r$. The *activity* of variable $x_i$ is $A_i^f = 2^{-n}\#\{x : f(x) \ne f(x \oplus e_i)\}$, where $e_i$ is the $i$-th unit vector of $\mathbb{F}_2^n$ (so $x \oplus e_i$ is $x$ with its $i$-th bit flipped) and $\#$ counts elements, and the *average sensitivity* is $s^f = \sum_i A_i^f$.

**Theorem.** Every variable in layer $l$ has the same activity

$$A^f_l = \frac{1}{2^{n-1}}\sum_{j=1}^{r-l+1}(-1)^{j-1}2^{\,n-\sum_{i=1}^{j+l-1}k_i},$$

and

$$s^f = \sum_{l=1}^r k_l A^f_l = \frac{1}{2^{n-1}}\sum_{l=1}^r k_l\sum_{j=1}^{r-l+1}(-1)^{j-1}2^{\,n-\sum_{i=1}^{j+l-1}k_i}.$$

## Expansion

Flipping a variable in layer $l$ changes $f$ only if all literals of layers $1,\ldots,l-1$ equal $1$ (otherwise an earlier layer canalizes) and the remaining literals of layer $l$ equal $1$; the probability of the latter event is $2^{-(k_1+\cdots+k_l-1)}$, and conditioned on it the flip changes the output exactly when the inner function $M_{l+1}(\cdots)\oplus1$ takes the value making the product sensitive, whose probability is computed from the Hamming-weight formula by inclusion–exclusion over deeper layers.

## Sources

- Yuan Li, John O. Adeyeye, David Murrugarra, Boris Aguilar and Reinhard Laubenbacher, "Boolean nested canalizing functions: A comprehensive analysis", Theoretical Computer Science 481 (2013), 24–36, <https://doi.org/10.1016/j.tcs.2013.02.020>; numbering as in arXiv:1204.5203: Theorem 5.2.
