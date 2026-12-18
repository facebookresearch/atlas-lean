# Reduction from CLWE to homogeneous CLWE by rejection sampling

There is a single randomized algorithm and a fixed polynomial $P$ with the following guarantee. The algorithm takes an integer $n\ge 1$, a parameter $\delta\in(0,1)$, and access to independent samples from a distribution on $\mathbb R^n\times(\mathbb R/\mathbb Z)$. Let $G_n$ be the centered Gaussian on $\mathbb R^n$ with covariance $I_n/(2\pi)$, where $I_n$ is the $n\times n$ identity matrix, and let $U$ be uniform on $\mathbb R/\mathbb Z$. For every $\beta,\gamma>0$ and every unit vector $w\in\mathbb R^n$, the algorithm outputs a sample from $H_{w,\sqrt{\beta^2+\delta^2},\gamma}$ if the input law is $A_{w,\beta,\gamma}$, and a sample from $G_n$ if the input law is $G_n\times U$. Under either input law, the expected time per output is at most $P(n,1/\delta)$. The algorithm is not given $\beta$, $\gamma$, or $w$.

## Proof sketch

The rejection test uses only the second coordinate, with acceptance probability proportional to a periodized Gaussian of width $\delta$. Under the null law the coordinates are independent, so conditioning on acceptance leaves the first coordinate distributed as $G_n$. Under the CLWE law, integrating out the second coordinate convolves the two periodized Gaussians, replacing the width $\beta$ by $\sqrt{\beta^2+\delta^2}$. The acceptance probability is at least $\delta/4$ under either law.

## Depends on

- [Continuous learning with errors (CLWE)](continuous-lwe.md)
- [Homogeneous continuous learning with errors (hCLWE)](homogeneous-continuous-lwe.md)

## Proof depends on

None.

## Sources

- Joan Bruna, Oded Regev, Min Jae Song, Yi Tang, "Continuous LWE", ACM STOC 2021, arXiv:2005.09595v2, Section 4, Lemma 4.1 and its proof.
