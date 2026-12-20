# Epoch count for square-root exploitation lengths

**Lemma.** Let $c,Q>0$ be real numbers, and let $T\ge1$ be an integer. For each positive integer $\ell$ set $s_\ell=\lfloor c\sqrt{\ell/Q}\rfloor$. Let $L_T$ be the least positive integer $L$ with $\sum_{\ell=1}^L(1+s_\ell)\ge T$. This minimum exists because each epoch has at least one round. Then

$$
L_T\le\left\lceil\left(\frac{3}{2c}\right)^{2/3}T^{2/3}Q^{1/3}\right\rceil\le1+\left(\frac{3}{2c}\right)^{2/3}T^{2/3}Q^{1/3}.
$$

**Proof.** Each epoch contributes $1+\lfloor c\sqrt{\ell/Q}\rfloor\ge c\sqrt{\ell/Q}$, even when its exploitation length is zero. For each positive integer $L$, monotonicity of the square root gives

$$
\sum_{\ell=1}^L(1+s_\ell)\ge\frac{c}{\sqrt Q}\int_0^L\sqrt{x}\,dx=\frac{2c}{3\sqrt Q}L^{3/2}.
$$

At the displayed ceiling this lower bound is at least $T$. The additive one accounts for rounding the epoch count up.

## Sources

- J. Langford and T. Zhang, *The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*, NeurIPS 2007, Corollary 3.1 (PDF p. 5) and Section 4.1 (PDF p. 6). The lemma makes the epoch count explicit for the Section 4.1 schedule with $Q=K\ln m$, where $K$ is the number of arms and $m$ is the policy class size. [Proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf)
