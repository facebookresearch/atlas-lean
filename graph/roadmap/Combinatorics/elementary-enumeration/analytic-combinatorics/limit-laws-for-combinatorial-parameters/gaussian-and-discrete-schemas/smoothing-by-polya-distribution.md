# Smoothing by Pólya's distribution and the distance between distribution functions

Let $F$ and $G$ be distribution functions on $\mathbb R$, with $G$ differentiable and $G'(x)\le\lambda<\infty$ for all $x$. Put $\Delta=F-G$ and $\eta=\sup_x|\Delta(x)|$. For $L>0$ let $H_L$ be the distribution function of Pólya's distribution with parameter $L$, put $\Delta_L(x)=\int\Delta(x-y)\,dH_L(y)$, and $\eta_L=\sup_x|\Delta_L(x)|$. Then

$$\eta_L\ge\frac{\eta}{2}-\frac{12\lambda}{\pi L},\qquad\text{that is,}\qquad \eta\le2\eta_L+\frac{24\lambda}{\pi L}.$$

## Depends on

- [Pólya's distribution](polya-distribution.md)

## Proof depends on

None.

## Proof outline

The supremum $\eta$ is attained as $\Delta(x_0)=\eta$ or $\Delta(x_0-)=-\eta$ for some $x_0$; replacing both laws by their reflections reduces to the first case. Then $\Delta(x_0+s)\ge\eta-\lambda s$ for $s\ge0$. With $\delta=\eta/(2\lambda)$ and $t=x_0+\delta$, one has $\Delta(t-x)\ge\eta/2+\lambda x$ for $|x|\le\delta$ and $\Delta(t-x)\ge-\eta$ otherwise. The tail bound $2\int_\delta^\infty h_L\le4/(\pi L\delta)$ and the symmetry of $h_L$ give $\Delta_L(t)\ge\eta/2-6\eta/(\pi L\delta)$, which is the claim.

## Sources

- Rick Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019; author's version 5 of 11 January 2019, §3.4.4, Lemma 3.4.18 and its proof, p. 158.
  <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>
