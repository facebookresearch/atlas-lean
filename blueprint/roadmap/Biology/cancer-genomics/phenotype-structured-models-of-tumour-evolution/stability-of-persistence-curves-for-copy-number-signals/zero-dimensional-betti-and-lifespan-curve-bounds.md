# Zero-dimensional Betti and lifespan curve bounds

This page compares two sliding-window point clouds built from copy-number ratio data. It asks how far apart their $0$-dimensional Betti curves, and their $0$-dimensional lifespan curves, can be in the $L^1$ norm. Both curves come from Vietoris–Rips or Čech filtrations. The answer is measured by the bottleneck distance between the two persistence diagrams.

**Persistence curves.** For a persistence diagram $D$ in homological dimension $i$, the Betti curve $\beta_i(D,t)$ counts the pairs $(b,d)\in D$ with $t\in(b,d]$. The lifespan curve $\ell_i(D,t)$ sums $d-b$ over the same pairs. In dimension $0$, reduced homology is used, which removes the infinite class. $\|\cdot\|_1$ is the $L^1$ norm over the filtration parameter $t$. Let $n_C$ be the number of pairs of $C$, $L_C$ the sum of their lifespans, and $W_\infty$ the bottleneck distance.

**General bound.** For persistence diagrams $C,D$,

$$\|\beta(C,\cdot)-\beta(D,\cdot)\|_1\le2\max(n_C,n_D)\,W_\infty(C,D)+\min(L_C,L_D),\qquad \|\ell(C,\cdot)-\ell(D,\cdot)\|_1\le2(L_C+L_D)\,W_\infty(C,D).$$

**Sliding-window copy-number data.** Copy-number data are treated as a time series, with position along the genome in place of time. A sliding-window embedding with window size $s$ maps the data to a point cloud whose points are vectors of $s$ consecutive copy-number ratios. Copy-number ratios lie in $[c_{\min},c_{\max}]$, where $c_{\min}$ and $c_{\max}$ are the minimal and maximal copy-number ratios. The sliding-window embedding therefore lies in $[c_{\min},c_{\max}]^s$, and its diameter is at most $d=\sqrt s\,(c_{\max}-c_{\min})$.

**Theorem.** Let $P,P'$ be two such clouds of $n$ points each, and let $C,D$ be the $0$-dimensional persistence diagrams of either the Vietoris–Rips or the Čech filtrations built on $P$ and $P'$. For $0$-dimensional Vietoris–Rips or Čech persistence, where at most $n$ components occur,

$$\|\beta_0(C,\cdot)-\beta_0(D,\cdot)\|_1\le n\bigl(2W_\infty(C,D)+\sqrt s\,(c_{\max}-c_{\min})\bigr),\qquad \|\ell_0(C,\cdot)-\ell_0(D,\cdot)\|_1\le4n\sqrt s\,(c_{\max}-c_{\min})\,W_\infty(C,D).$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Insert into the general bound the cap $n$ on the number of pairs and the cap $L\le n\cdot d$ on total lifespan. Beyond scale $d$, every ball contains the whole cloud, so the complex is a contractible simplex and every class has died. $W_\infty$ is itself stable under perturbations of the points. As a result, the bounds make lifespan curves conditionally stable and quantify the instability of Betti curves. These bounds compare one test patient with one control patient. In the TAaCGH association test, per-patient curves are averaged within the test and control groups. The $L^2$ norm of the difference of the averages is then used as a permutation-test statistic. Persistence diagrams have no mean, so the bounds do not transfer to the averaged curves.

## Sources

- J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga, R. Sazdanovic, "TAaCGH suite for detecting cancer-specific copy number changes using topological signatures", *Entropy* 24(7):896 (2022), Section 3, Theorem 4, <https://doi.org/10.3390/e24070896>, PMCID PMC9318413.
