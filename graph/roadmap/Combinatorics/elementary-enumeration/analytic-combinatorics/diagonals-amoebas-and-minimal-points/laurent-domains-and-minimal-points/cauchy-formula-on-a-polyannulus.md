# Cauchy integral formula on a polyannulus

Let $n\ge 1$, $c\in\mathbb C^n$ and $a,b\in\mathbb R^n$ with positive entries. The polyannulus with centre $c$, inner radius $a$ and outer radius $b$ is

$$D=\{z\in\mathbb C^n : a_j<|z_j-c_j|<b_j\text{ for all }j\}.$$

For $\eta\in\{a,b\}^n$ let $T^\eta=\{z\in\mathbb C^n : |z_j-c_j|=r_j\text{ for all }j\}$, where $r_j=a_j$ if $\eta_j=a$ and $r_j=b_j$ if $\eta_j=b$, and let $\operatorname{sgn}(\eta)=(-1)^{\#\{j:\eta_j=a\}}$. Let $U\subseteq\mathbb C^n$ be open, let $f$ be holomorphic on $U$, and suppose that the closure of $D$ lies in $U$. Then for every $w\in D$,

$$f(w)=\frac{1}{(2\pi i)^n}\sum_{\eta\in\{a,b\}^n}\operatorname{sgn}(\eta)\int_{T^\eta}\frac{f(z)}{(z_1-w_1)\cdots(z_n-w_n)}\,dz_1\cdots dz_n,$$

where each integral is the iterated circle integral with every coordinate circle traversed once counterclockwise.

## Depends on

None.

## Proof depends on

None.

## Proof outline

For $n=1$ this is the Cauchy integral formula in an annulus, $f(w)=\frac1{2\pi i}\Bigl(\int_{|z-c|=b}\frac{f(z)}{z-w}\,dz-\int_{|z-c|=a}\frac{f(z)}{z-w}\,dz\Bigr)$. The general case follows by induction on $n$, applying the one-variable formula in the last coordinate.

## Expansion

A good expansion adds a page for the case $n=1$, the Cauchy integral formula in an annulus, and links it under `## Proof depends on`.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Appendix A, §A.4, the definition of a polyannulus and Proposition A.29 with its proof, printed p. 479. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
