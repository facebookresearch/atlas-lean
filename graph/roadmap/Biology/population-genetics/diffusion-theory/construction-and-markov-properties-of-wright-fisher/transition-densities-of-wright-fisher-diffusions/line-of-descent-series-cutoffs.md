# Decreasing tails of the line-of-descent series

Fix real $\theta>0$ and $t>0$. For integers $k\ge m\ge0$, let $b_k(m)$ be the
magnitude of the term at index $k$ in the [entrance series](transition-probabilities-q-theta-n-t-of-the-non.md)
for the probability that the mutation line count from infinity is $m$ at time
$t$. Set $b_0(0)=1$. For $k\ge1$, with $\Gamma$ denoting Euler's gamma
function, write

$$
a^\theta_{km}=\frac{(\theta+2k-1)\,\Gamma(\theta+m+k-1)}
{\Gamma(\theta+m)\,m!\,(k-m)!},\qquad
b_k(m)=a^\theta_{km}\,e^{-k(k+\theta-1)t/2}.
$$

Measure the first strict decrease by its offset from $m$:

$$
C_m=\inf\{i\in\mathbb Z_{\ge0}: b_{m+i+1}(m)<b_{m+i}(m)\}.
$$

For $0\le\varepsilon<1$ define a common cutoff by

$$
D_\varepsilon=\inf\left\{k\in\mathbb Z_{\ge0}:
 k\ge\frac1t-\frac{\theta+1}{2},\quad
 (\theta+2k+1)e^{-(2k+\theta)t/2}<1-\varepsilon\right\}.
$$

Use $\inf\varnothing=+\infty$. Both cutoffs are finite. For every $m$, the
terms $b_k(m)$ decrease strictly to zero starting at $k=m+C_m$. For
$m>D_\varepsilon$ every ratio $b_{k+1}(m)/b_k(m)$ with $k\ge m$ is less than
$1-\varepsilon$. In particular $C_m=0$ for all $m>D_0$.

## Depends on

- [Entrance series for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)

## Proof depends on

No additional prerequisites.

## Expansion

The ratio analysis separates the initial step $b_1(0)/b_0(0)$ from the
positive indices. Persistence of a strict decrease for a fixed $m$ and the
uniform estimate for large $m$ are distinct parts of the cutoff result.

## Sources

The cutoff and ratio bounds are derived here. The inherited reference for
notation is P. A. Jenkins and D. Spanò, *Exact simulation of the Wright–Fisher
diffusion*, Annals of Applied Probability 27 (2017), 1478–1509,
<https://doi.org/10.1214/16-AAP1236>, preprint <https://arxiv.org/abs/1506.06998>,
Section 2.2, equation (5) and Proposition 1 with equations (7)–(8) (not read; unverified).
