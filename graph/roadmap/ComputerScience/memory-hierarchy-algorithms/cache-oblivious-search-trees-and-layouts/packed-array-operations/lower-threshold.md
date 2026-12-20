# Lower density threshold in a packed memory array

Let $0<\rho_L<\rho_R<\tau_R<1$ be real parameters. In a tree of height $h$ the lower density threshold at depth $d$ is

$$
\rho(d)=\rho_R+\frac{d}{h}(\rho_L-\rho_R).
$$

Here $h,d$ are natural numbers. For $h>0$ this bound increases linearly from $\rho_L$ at the leaves to $\rho_R$ at the root. With the convention $x/0=0$, a tree of height zero uses the root value. The formula also takes depths beyond $h$ without clipping them.

## Sources

- Michael A. Bender, Erik D. Demaine and Martín Farach-Colton, [*Cache-Oblivious B-Trees*](https://erikdemaine.org/papers/CacheObliviousBTrees_SICOMP/paper.pdf), SIAM Journal on Computing 35(2) (2005), §2.3, p. 9 of the authors' copy, for depths in a tree of positive height. The other arguments use this definition's conventions.
