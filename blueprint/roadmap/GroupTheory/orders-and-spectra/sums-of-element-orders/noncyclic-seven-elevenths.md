# The sharp seven-elevenths bound for noncyclic groups

If $G$ is a finite noncyclic group of order $n$, then

$$
\psi(G)\leq\frac{7}{11}\psi(C_n).
$$

Equality holds if and only if $G\cong(C_2\times C_2)\times C_m$ for some odd positive integer $m$ (so $n=4m$). In particular, $C_2\times C_2$ has order sum $7$, whereas $\psi(C_4)=11$.

For the least-prime bound, write $f(q)=(q^3-q+1)(q+1)/(q^5+1)$. We have $f(2)=7/11$. For $q\ge3$, the elementary inequality $2q^3-q^2-q+2>0$ gives

$$f(q) < \frac{1}{q-1}\le\frac12 < \frac7{11}.$$

Thus equality in the seven-elevenths bound forces the least prime divisor to be $2$, and its equality cases are exactly those of the least-prime theorem at $q=2$.

## Depends on

- [Sum of element orders](sum-of-element-orders.md)
- [Cyclic subgroups](../../group-basics/cyclic-subgroup.md)

## Proof depends on

- [Least-prime bound](least-prime-noncyclic-bound.md)

## Sources

- M. Herzog, P. Longobardi and M. Maj, *An exact upper bound for sums of element orders in non-cyclic finite groups*, Journal of Pure and Applied Algebra **222** (2018), 1628–1642.
- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Theorem B and the paragraph following it.
