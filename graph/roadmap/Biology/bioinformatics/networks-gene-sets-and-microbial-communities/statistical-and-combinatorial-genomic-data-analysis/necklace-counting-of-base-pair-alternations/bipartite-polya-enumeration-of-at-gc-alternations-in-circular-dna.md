# Bipartite Pólya enumeration of AT/GC alternations in circular DNA

**Setting.** A circular (periodic) double-stranded DNA chain of $N_{AT}$ adenine–thymine and $N_{GC}$ guanine–cytosine base pairs has an even number $\alpha = 2M$ of **alternations** (positions where an AT pair is followed by a GC pair or vice versa); equivalently it consists of $M$ AT-blocks and $M$ GC-blocks, alternating around the circle, each of length at least one. Configurations equal up to rotation and reflection of the circle are identified, so one counts orbits of the dihedral group $D_M$ acting on the $2M$ blocks.

**Definitions.** A group action of a finite group $G$ on $A = X \sqcup Y$ is **partition-preserving** if $gx \in X \iff x \in X$. Its **bipartite cycle index** is

$$\tilde Z_G(x_1,\dots,x_n, y_1,\dots,y_n) = \frac1{|G|}\sum_{g\in G}\prod_k x_k^{C^X_k(g)}\,y_k^{C^Y_k(g)},$$

where $C^X_k(g)$ and $C^Y_k(g)$ count the $k$-cycles of $g$ inside $X$ and inside $Y$.

**Theorem (bipartite Pólya enumeration).** Let a finite group $G$ act partition-preservingly on a finite set $A = X \sqcup Y$, and let colours $\Omega = \Omega_X \sqcup \Omega_Y$ carry weights in the positive integers with generating functions $f_X, f_Y$, and let valid colourings assign $\Omega_X$-colours to $X$ and $\Omega_Y$-colours to $Y$. Then the bivariate generating function, by total weight in $\Omega_X$ and in $\Omega_Y$, of the number of orbits of valid colourings is

$$\mathrm{Orbits}(x,y) = \tilde Z_G\big(f_X(x), f_X(x^2), \dots;\ f_Y(y), f_Y(y^2), \dots\big).$$

**Application.** Colouring each block by its length gives $f(x) = x + x^2 + \dots = x/(1-x)$. With Euler's totient $\varphi$, for $M$ odd

$$\mathrm{Orbits}(x,y) = \frac1{2M}\sum_{d\mid M}\varphi(d)f(x^d)^{M/d}f(y^d)^{M/d} + \frac12 f(x)f(y)f(x^2)^{\frac{M-1}2}f(y^2)^{\frac{M-1}2},$$

and for $M$ even the reflection term is replaced by $\frac14 f(x)^2f(x^2)^{\frac{M-2}2}f(y^2)^{\frac M2} + \frac14 f(y)^2f(y^2)^{\frac{M-2}2}f(x^2)^{\frac M2}$. The number of distinct circular chains with $2M$ alternations is the coefficient of $x^{N_{AT}}y^{N_{GC}}$, computable in closed form from

$$[x^r]f(x^a)^b = \begin{cases} 1, & b = r = 0,\\ \binom{r/a - 1}{b - 1}, & b \ge 1,\ a \mid r,\ r \ge ab,\\ 0, & \text{otherwise}\end{cases}$$

(the case $b = 0$ occurs in the reflection terms for $M = 1, 2$); normalizing over $M$ gives the probability distribution of the number of alternations, a measure of sequence heterogeneity which, the source notes, could affect the chain's dynamics.

## Remarks

**The source's version.** Lemma 5, eq. (2.17), prints the case $b = 0$ as "$1$ if $b = 0$ and $a = 0$" and "$0$ if $b = 0$ and $a > 0$". As printed, it fails: see the Expansion.

## Expansion

- Check (derived, not stated in the source) that $f(x^a)^0 = 1$, so that $[x^r]f(x^a)^0 = 1$ exactly when $r = 0$; for instance $a = 2$, $b = 0$, $r = 0$ gives $1$, where (2.17) as printed gives $0$.

## Depends on

- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Sources

- Malcolm Hillebrand, Guy Paterson-Jones, George Kalosakas and Charalampos Skokos, "Distribution of Base Pair Alternations in a Periodic DNA Chain: Application of Pólya Counting to a Physical System", *Regular and Chaotic Dynamics* 23 (2018), 135–151, <https://doi.org/10.1134/s1560354718020016>; preprint arXiv:1805.06245v1 (2018), §2.3 (Definition (Partition-Preserving Group Action); Definition (Bipartite Cycle Index), eq. (2.8); Theorem 1, eq. (2.9), and its Corollary, eq. (2.12)), §2.5 (Lemma 5, eq. (2.17)) and §3 (eqs. (3.2), (3.3)). The page's case $b = r = 0$ is the form the paper's Appendix code implements; (2.17) as printed is quoted under Remarks.
