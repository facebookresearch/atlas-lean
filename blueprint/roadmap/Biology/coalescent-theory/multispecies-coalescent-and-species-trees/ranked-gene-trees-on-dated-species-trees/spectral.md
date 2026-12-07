# Spectral

Let $r_j=\operatorname{totalRate}(P,G,q+j)$ for $0\le j\le m$. The spectral
expression at duration $t$ is

$$\sum_{j=0}^m \frac{\exp(-r_jt)}{\prod_{0\le k\le m,\ k\ne j}(r_k-r_j)}.$$

Indices run from young to old. The empty product is one. As a real expression this uses
Lean's total division even when rates coincide. No transition interpretation is part of the
definition; equality with the ordered integral on a feasible epoch is the content of Eq. 4.
