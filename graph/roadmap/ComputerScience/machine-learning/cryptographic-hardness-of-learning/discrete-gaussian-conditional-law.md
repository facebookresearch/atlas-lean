# Conditional law of a discrete Gaussian after Gaussian noise

Let $n\ge 1$ be an integer, let $L\subset\mathbb R^n$ be the integer span of a basis of $\mathbb R^n$, and let $r,s>0$. For $a\in\mathbb R^n$ and $b>0$, write $D_{a+L,b}$ for the law on $a+L$ giving each point $x$ mass proportional to $\exp(-\pi\|x\|_2^2/b^2)$, where $\|\cdot\|_2$ is the Euclidean norm. Draw $X\sim D_{L,r}$ and, independently, a centered Gaussian $V$ with covariance $s^2 I_n/(2\pi)$, where $I_n$ is the $n\times n$ identity matrix. Put $Y=X+V$ and $t=\sqrt{r^2+s^2}$. For each $y\in\mathbb R^n$, the conditional law obtained by Bayes' rule from the density of $Y$ given $X$ satisfies

$$
\mathcal L\bigl(X-(r/t)^2y\mid Y=y\bigr)=D_{L-(r/t)^2y,\,rs/t}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Joan Bruna, Oded Regev, Min Jae Song, Yi Tang, "Continuous LWE", ACM STOC 2021, arXiv:2005.09595v2, Section 3.2, Claim 3.6.
