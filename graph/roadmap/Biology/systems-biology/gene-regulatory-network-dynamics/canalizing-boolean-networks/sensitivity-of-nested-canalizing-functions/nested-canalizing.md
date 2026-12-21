# Layer form of a Boolean rule

Assign each of $n$ bits a natural number $d_i$ and
an exceptional value $a_i$. For $j=0,\ldots,r-1$, let $M_j$ be the conjunction of
$x_i\ne a_i$ over the bits with $d_i=j$. Set $f_r=0$ and $f_j=M_j\land\neg f_{j+1}$.
The rule returns $f_0$, before any final output flip. An empty conjunction is true;
labels outside the indicated range have no effect. The nested canalizing case uses all
bits, nonempty layers and at least two bits in the last layer.

## Sources

- [Y. Li, J. O. Adeyeye, D. Murrugarra, B. Aguilar and R. Laubenbacher, *Boolean nested canalizing functions: a comprehensive analysis* (Theorem 4.2) (not read; unverified)](<https://arxiv.org/abs/1204.5203v2>).
