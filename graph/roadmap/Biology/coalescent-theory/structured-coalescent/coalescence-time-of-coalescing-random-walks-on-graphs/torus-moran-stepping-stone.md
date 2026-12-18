# Neutral Moran stepping-stone model on a two-dimensional torus

Let $M\ge 1$ be an integer and $0<\nu\le 1$. Fix a probability mass function $q$ on $\mathbb Z^2$ with $q(0)=0$, $q(z)=q(-z)$, and $q(z_1,z_2)=q(z_2,z_1)$. Assume its support generates $\mathbb Z^2$, is contained in $\{z:\max(|z_1|,|z_2|)<K\}$ for some integer $K\ge 2$, and that its covariance matrix is $\sigma^2 I_2$ with $\sigma^2>0$, where $I_2$ is the two-dimensional identity matrix. For an integer $L\ge 2K$, put $M$ haploid slots at each site of $V_L=(\mathbb Z/L\mathbb Z)^2$, and write $q_L$ for the law of a $q$-distributed displacement reduced modulo $L$. In the neutral continuous-time stepping-stone model, each slot has its own independent rate-one Poisson clock on $\mathbb R$. At a clock ring in colony $x$, choose a parental colony according to $(1-\nu)\mathbf 1_{\{x=y\}}+\nu q_L(y-x)$ for $y\in V_L$, choose a parent uniformly among its $M$ slots, and replace the individual in the ringing slot by a copy of that parent without mutation. The parental choices at different rings are independent, and the ringing slot is eligible to be its own parent.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Zähle, J. T. Cox and R. Durrett, The stepping stone model. II: Genealogies and the infinite sites model, Annals of Applied Probability 15 (2005), 671–699, doi:10.1214/105051604000000701, Section 1, p. 672.
