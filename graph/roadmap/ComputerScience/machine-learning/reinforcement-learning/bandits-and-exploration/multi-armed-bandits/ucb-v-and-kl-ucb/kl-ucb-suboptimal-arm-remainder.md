# Fixed-sample remainder for a suboptimal kl-UCB arm

Let $(X_i)_{i\ge1}$ be independent identically distributed random variables supported on $[0,1]$ with mean $p$. Fix a comparison mean $q$ with $0<p<q<1$ and a real budget $F>0$. Let $\overline X_n=n^{-1}\sum_{i=1}^n X_i$ for each integer $n\ge1$. With $d_{\mathrm{BER}}$ denoting binary relative entropy and $\log$ the natural logarithm, put

$$
D=d_{\mathrm{BER}}(p,q)>0,\qquad L=\log\frac{q(1-p)}{p(1-q)}>0,\qquad n_0=\left\lceil\frac{F}{D}\right\rceil.
$$

Then

$$
\sum_{n=n_0+1}^{\infty}\mathbb P\bigl\{\overline X_n\ge q\ \text{or}\ n d_{\mathrm{BER}}(\overline X_n,q)\le F\bigr\}\le \frac{\sqrt{2\pi}\,L}{D^{3/2}}\sqrt F+\frac{2L^2}{D^2}.
$$

## Depends on

- [Binary relative entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Moment generating function of a law on [0, 1] below that of the Bernoulli law](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/moment-generating-function-below-the-bernoulli-one.md)

## Remarks

The derivative of $d_{\mathrm{BER}}(\cdot,q)$ at $p$ is $-L$, so convexity gives $d_{\mathrm{BER}}(x,q)\ge D-L(x-p)$ for $x\in[0,1]$. At $x=q$ this gives $q-p\ge D/L$. Consequently either event inside the probability forces $\overline X_n\ge p+u_n$, where $u_n=(D-F/n)/L>0$ and $p+u_n<q$. Exponential Markov with the Bernoulli moment generating function bound gives probability at most $\exp(-n d_{\mathrm{BER}}(p+u_n,p))$. The second derivative of $d_{\mathrm{BER}}(\cdot,p)$ on $(0,1)$ is at least $4$, so a weaker bound is $\exp(-n u_n^2)$.

Write $r=F/D$, $s=n-r$ and $c=D^2/(2L^2)$. Then $n u_n^2=2cs^2/(r+s)\ge c\min\{s^2/r,s\}$, and the probability is at most $\exp(-cs^2/r)+\exp(-cs)$. For $n>n_0$, one has $s\ge n-n_0$. Both terms decrease with $s$, so the sum is bounded by the integrals of $\exp(-cx^2/r)$ and $\exp(-cx)$ for real $x\ge0$. Their sum is $\sqrt{\pi r/c}/2+1/c$, which is at most the displayed bound.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, “Kullback–Leibler upper confidence bounds for optimal sequential allocation,” *The Annals of Statistics* 41(3) (2013), 1516–1541, <https://arxiv.org/pdf/1210.1136v4>: reprint Section 3.1, equations (8)–(10), p. 10, for the fixed-sample remainder and cutoff; Section 6.1, Lemma 1 and Corollary 1, p. 17, for the moment generating function bound and the finite-time result; Section 6.1, p. 18, for the binary relative entropy comparison with squared distance. The displayed remainder bound is derived above from these ingredients.
