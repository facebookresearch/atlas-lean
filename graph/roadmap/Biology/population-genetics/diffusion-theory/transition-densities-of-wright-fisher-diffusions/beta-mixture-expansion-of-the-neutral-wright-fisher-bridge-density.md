# Beta-mixture expansion of the neutral Wright–Fisher bridge density

Let $\theta_1,\theta_2>0$, put $\theta=\theta_1+\theta_2$, and let $f(x,y;r)$ be the neutral Wright–Fisher transition density with these mutation parameters, using the representation on [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md). Write $q_m^\theta(r)$ for the [entrance probabilities of the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md), for $r>0$ and integers $m\ge0$.

For positive real numbers $a,b$, write $B(a,b)$ for the beta function and, for $0<u<1$, write

$$
D_{a,b}(u)=\frac{u^{a-1}(1-u)^{b-1}}{B(a,b)}
$$

for the [Beta$(a,b)$ density](../../../../Probability/distributions/continuous/beta-distribution/README.md). For an integer $m\ge0$, $0<x<1$, and an integer $0\le l\le m$, write

$$
B_{m,x}(l)=\binom{m}{l}x^l(1-x)^{m-l}
$$

for the [Binomial$(m,x)$ mass function](../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md). For $a,b>0$, an integer $k\ge0$, and an integer $0\le j\le k$, write

$$
DM_{a,b;k}(j)=\binom{k}{j}\frac{B(a+j,b+k-j)}{B(a,b)}
$$

for the [beta-binomial mass function](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/beta-binomial/beta-binomial-pmf.md) on $\{0,1,\ldots,k\}$, in the [beta-function form](../../../../Probability/distributions/continuous/choose-mul-beta-div-beta-eq-beta-binomia.md).

Fix $x,y,z\in(0,1)$ and $0<s<t$. Define the interior bridge density by

$$
f_{z,t}(x,y;s)=\frac{f(x,y;s)f(y,z;t-s)}{f(x,z;t)}.
$$

Then

$$
f_{z,t}(x,y;s)=
\sum_{m=0}^{\infty}\sum_{k=0}^{\infty}
\sum_{l=0}^{m}\sum_{j=0}^{k}
p_{m,k,l,j}
D_{\theta_1+l+j,\;\theta_2+m+k-l-j}(y),
$$

where, for nonnegative integers $m,k,l,j$ satisfying $0\le l\le m$ and $0\le j\le k$, the weights are

$$
p_{m,k,l,j}=
B_{m,x}(l)
D_{\theta_1+j,\;\theta_2+k-j}(z)
DM_{\theta_1+l,\;\theta_2+m-l;\;k}(j)
\frac{q_m^\theta(s)q_k^\theta(t-s)}{f(x,z;t)}.
$$

Set $p_{m,k,l,j}=0$ for all other nonnegative integer quadruples. The indices $m$ and $k$ include zero; when $m=0$ only $l=0$ occurs, and when $k=0$ only $j=0$ occurs.

## Depends on

- [Exact simulation of the Wright–Fisher diffusion](exact-simulation-of-the-wright-fisher-diffusion.md)
- [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md)
- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)
- [Binomial law as a probability measure](../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Beta-binomial mass function](../../../../Probability/distributions/discrete/negative-binomial-and-beta-binomial-distribution/beta-binomial/beta-binomial-pmf.md)
- [Beta-function form of the beta-binomial mass](../../../../Probability/distributions/continuous/choose-mul-beta-div-beta-eq-beta-binomia.md)
- [Moments of the beta distribution](../../../../Probability/distributions/continuous/beta-distribution/README.md)
- [Beta density integrates to one](../../../../Probability/distributions/continuous/beta-distribution/integral-beta-pdfreal.md)

## Proof depends on

- [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md), for the transition-density expansion substituted into equation (11).
- The source steps in Jenkins and Spanò 2017, Section 7, proof of Proposition 2: substitution of the transition-density expansion into the bridge-density expression, multiplication by $B(\theta_1+l+j,\theta_2+m-l+k-j)/B(\theta_1+l+j,\theta_2+m-l+k-j)$, and rearrangement.

## Expansion

- Resolve the proof dependencies of [Beta-mixture marginals for every mutation Wright-Fisher solution](line-of-descent-mixture-representation-of-the-tr.md), including the justification of the transition-density mixture used in Section 2.1.
- Place the beta-function normalization and rearrangement steps from Section 7's proof of Proposition 2 on prerequisite pages.
- Justify the identification of equation (11) with the interior bridge law using the results cited in Section 3.1: Fitzsimmons, Pitman and Yor (1992) and Schraiber, Griffiths and Evans (2013).

## Sources

- P. A. Jenkins and D. Spanò, *Exact simulation of the Wright–Fisher diffusion*, Annals of Applied Probability 27 (2017), 1478–1509, Section 2.1; Section 3.1, Proposition 2 and equations (11)–(13); Section 7, proof of Proposition 2. <https://doi.org/10.1214/16-AAP1236> <https://arxiv.org/abs/1506.06998>
