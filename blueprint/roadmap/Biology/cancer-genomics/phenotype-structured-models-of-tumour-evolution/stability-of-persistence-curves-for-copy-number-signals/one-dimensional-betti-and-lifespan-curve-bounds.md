# One-dimensional Betti and lifespan curve bounds

This page compares two sliding-window point clouds built from copy-number ratio data. It asks how far apart their $1$-dimensional Vietoris–Rips Betti curves, and their $1$-dimensional lifespan curves, can be in the $L^1$ norm. The answer is measured by the bottleneck distance between the two persistence diagrams.

**Persistence curves.** For a persistence diagram $D$ in homological dimension $i$, the Betti curve $\beta_i(D,t)$ counts the pairs $(b,d)\in D$ with $t\in(b,d]$. The lifespan curve $\ell_i(D,t)$ sums $d-b$ over the same pairs. $\|\cdot\|_1$ is the $L^1$ norm over the filtration parameter $t$. Let $n_C$ be the number of pairs of $C$, $L_C$ the sum of their lifespans, and $W_\infty$ the bottleneck distance.

**General bound.** For persistence diagrams $C,D$,

$$\|\beta(C,\cdot)-\beta(D,\cdot)\|_1\le2\max(n_C,n_D)\,W_\infty(C,D)+\min(L_C,L_D),\qquad \|\ell(C,\cdot)-\ell(D,\cdot)\|_1\le2(L_C+L_D)\,W_\infty(C,D).$$

**Sliding-window copy-number data.** Copy-number data are treated as a time series, with position along the genome in place of time. A sliding-window embedding with window size $s$ maps the data to a point cloud whose points are vectors of $s$ consecutive copy-number ratios. Copy-number ratios lie in $[c_{\min},c_{\max}]$, where $c_{\min}$ and $c_{\max}$ are the minimal and maximal copy-number ratios. The sliding-window embedding therefore lies in $[c_{\min},c_{\max}]^s$, and its diameter is at most $d=\sqrt s\,(c_{\max}-c_{\min})$.

**Theorem.** Let $P,P'$ be two such clouds of $n$ points each, and let $C,D$ be the $1$-dimensional persistence diagrams of the Vietoris–Rips filtrations built on $P$ and $P'$. Let $N_1(n)=\lfloor n/2\rfloor\lceil n/2\rceil-(n-1)$. For $1$-dimensional Vietoris–Rips persistence with pairwise-distinct distances,

$$\|\beta_1(C,\cdot)-\beta_1(D,\cdot)\|_1\le N_1(n)\bigl(2W_\infty(C,D)+\sqrt s\,(c_{\max}-c_{\min})\bigr),$$

$$\|\ell_1(C,\cdot)-\ell_1(D,\cdot)\|_1\le4N_1(n)\,\sqrt s\,(c_{\max}-c_{\min})\,W_\infty(C,D).$$

## Depends on

- [Maximal number of one-dimensional Vietoris–Rips persistence pairs](maximal-number-of-one-dimensional-vietoris-rips-persistence-pairs.md)

## Proof depends on

None.

## Expansion

Insert into the general bound the cap $N_1(n)$ on the number of pairs and the cap $L\le N_1(n)\cdot d$ on total lifespan. Beyond scale $d$, every ball contains the whole cloud, so the complex is a contractible simplex and every class has died. $W_\infty$ is itself stable under perturbations of the points. As a result, the bounds make lifespan curves conditionally stable and quantify the instability of Betti curves. These bounds compare one test patient with one control patient. In the TAaCGH association test, per-patient curves are averaged within the test and control groups. The $L^2$ norm of the difference of the averages is then used as a permutation-test statistic. Persistence diagrams have no mean, so the bounds do not transfer to the averaged curves.

## Sources

- J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga, R. Sazdanovic, "TAaCGH suite for detecting cancer-specific copy number changes using topological signatures", *Entropy* 24(7):896 (2022), Section 3, Theorem 3, <https://doi.org/10.3390/e24070896>, PMCID PMC9318413.
