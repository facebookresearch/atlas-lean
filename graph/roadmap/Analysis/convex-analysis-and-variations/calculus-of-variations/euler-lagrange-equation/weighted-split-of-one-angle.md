# The best weighted split of one angle

Let $N\ge2$ and $w_1,\ldots,w_N>0$. For $0\le s<N\pi/2$ let $h(s)\ge0$ be the solution of $\sum_{j=1}^N\arctan(h(s)/w_j)=s$, and let

$$
G(s)=\sup\Bigl\{\sum_{j=1}^Nw_j\log\cos t_j:\ t_j\in[0,\pi/2),\ \sum_{j=1}^Nt_j=s\Bigr\}.
$$

1. $h(s)$ exists and is unique, and $h$ is continuous and strictly increasing with $h(0)=0$.
2. The supremum is attained exactly at $t_j=\arctan(h(s)/w_j)$, and

    $$
    G(s)=-\sum_{j=1}^N\frac{w_j}2\log\Bigl(1+\frac{h(s)^2}{w_j^2}\Bigr).
    $$

3. $G$ is concave and nonincreasing on $[0,N\pi/2)$, $G(0)=0$, and $G$ has the right derivative $0$ at $0$.

If all $w_j$ equal $w$, then $h(s)=w\tan(s/N)$ and $G(s)=Nw\log\cos(s/N)$.

## Depends on

None.

## Proof depends on

- [First-order condition for convexity](../../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md), applied to $-\sum_jw_j\log\cos t_j$
- $\cos(\arctan u)=(1+u^2)^{-1/2}$ (Mathlib, `Real.cos_arctan`) and $\log x\le x-1$ for $x>0$ (Mathlib, `Real.log_le_sub_one_of_pos`)

## Expansion

The proof uses the strict concavity of $\log\cos$ and the Lagrange condition $w_j\tan t_j=h$. No further steps need pages.

## Sources

The statement and its proof are derived here.
