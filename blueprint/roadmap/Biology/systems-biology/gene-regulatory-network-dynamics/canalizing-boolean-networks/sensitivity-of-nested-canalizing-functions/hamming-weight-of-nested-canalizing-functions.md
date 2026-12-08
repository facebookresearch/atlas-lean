# Hamming weight of nested canalizing functions

This page counts the inputs on which a Boolean nested canalizing function, written in its layer form, takes the value $1$, and the inputs on which it takes the value $0$, in terms of the sizes of its layers.

**Setting.** A Boolean function $f:\mathbb{F}_2^n \to \mathbb{F}_2$, $n \ge 2$, is *nested canalizing* (NCF) iff it can be written uniquely in layer form

$$f = M_1\Big(M_2\big(\cdots(M_{r-1}(M_r \oplus 1)\oplus 1)\cdots\big)\oplus 1\Big)\oplus b,\qquad M_i = \prod_{j=1}^{k_i}(x_{i_j}\oplus a_{i_j}),$$

where $a_{i_j}, b \in \mathbb{F}_2$, the extended monomials $M_i$ use disjoint variable sets partitioning $\{1,\ldots,n\}$, $k_i$ is the number of variables of $M_i$, $k_i \ge 1$ for $i<r$, $k_r \ge 2$, and $k_1 + \cdots + k_r = n$; $r$ is the number of layers. The *Hamming weight* $W(g)$ of a Boolean function $g$ on $\mathbb{F}_2^n$ is the number of inputs $x \in \mathbb{F}_2^n$ with $g(x) = 1$, that is, the number of 1's in its truth table. The empty sum $\sum_{i=1}^{0}k_i$ is read as $0$.

**Theorem.** With $f_1 = M_1$ and $f_r = M_1(M_2(\cdots(M_r\oplus1)\cdots)\oplus1)$,

$$W(f_r) = \sum_{j=1}^{r}(-1)^{j-1}2^{\,n-\sum_{i=1}^{j}k_i},\qquad W(f_r\oplus 1) = \sum_{j=0}^{r}(-1)^j 2^{\,n-\sum_{i=1}^j k_i}.$$

## Sources

- Yuan Li, John O. Adeyeye, David Murrugarra, Boris Aguilar and Reinhard Laubenbacher, "Boolean nested canalizing functions: A comprehensive analysis", Theoretical Computer Science 481 (2013), 24–36, <https://doi.org/10.1016/j.tcs.2013.02.020>; numbering as in arXiv:1204.5203: Theorem 5.1.
