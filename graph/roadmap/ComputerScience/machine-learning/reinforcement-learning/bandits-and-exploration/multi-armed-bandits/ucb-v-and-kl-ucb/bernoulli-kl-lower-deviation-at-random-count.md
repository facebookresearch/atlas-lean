# Binary relative entropy lower deviation at a random sample count

Let $t\ge2$ be an integer and let $X_1,\ldots,X_t$ be independent identically distributed random variables supported on $[0,1]$ with mean $\mu\in(0,1)$. Define $\overline X_n=n^{-1}\sum_{i=1}^n X_i$ for $1\le n\le t$. Let $N$ be any random variable on the same probability space taking values in $\{1,\ldots,t\}$. It need not be independent of the observations or be a stopping time. For every real $\varepsilon>1$,

$$
\mathbb P\!\left\{\overline X_N<\mu,\ N d_{\mathrm{BER}}(\overline X_N,\mu)\ge\varepsilon\right\}\le e\lceil\varepsilon\log t\rceil\exp(-\varepsilon),
$$

where $d_{\mathrm{BER}}$ is binary relative entropy, $\log$ is the natural logarithm, and $e$ is its base.

## Depends on

- [Binary relative entropy](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Moment generating function of a law on [0, 1] below that of the Bernoulli law](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/moment-generating-function-below-the-bernoulli-one.md)

## Remarks

Set $r=\varepsilon/(\varepsilon-1)$ and cover $1,\ldots,t$ by the blocks $r^{j-1}\le n\le r^j$ for $1\le j\le\lceil\log t/\log r\rceil$. Within a block the event implies $d_{\mathrm{BER}}(\overline X_n,\mu)\ge\varepsilon/r^j$ and $\overline X_n<\mu$. If the threshold exceeds $d_{\mathrm{BER}}(0,\mu)$ the event is empty. Otherwise let $x\in[0,\mu)$ solve $d_{\mathrm{BER}}(x,\mu)=\varepsilon/r^j$. Monotonicity in the first argument below $\mu$ gives $\overline X_n\le x$.

For $x>0$ use the negative tilt $\lambda=\log(x(1-\mu)/(\mu(1-x)))$. The process $M_n=\exp(\lambda\sum_{i=1}^n X_i-n\log(1-\mu+\mu e^\lambda))$ starts at $M_0=1$ and is a nonnegative supermartingale by the moment generating function bound. On the block event it reaches at least $\exp(n d_{\mathrm{BER}}(x,\mu))\ge\exp(\varepsilon-1)$. Stopping at the first crossing or at $t$ bounds the block probability by $\exp(1-\varepsilon)$. For $x=0$, bound the crossing probability first with a positive threshold for the empirical mean and let that threshold decrease to zero. Finally $\log r\ge1/\varepsilon$, so the number of blocks is at most $\lceil\varepsilon\log t\rceil$.

## Sources

- O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, “Kullback–Leibler upper confidence bounds for optimal sequential allocation,” *The Annals of Statistics* 41(3) (2013), 1516–1541, <https://arxiv.org/pdf/1210.1136v4>: reprint Section 4.2, equation (13), p. 14, for the random-count deviation bound; Section 6.1, Lemma 1, first inequality, p. 17, for the Bernoulli moment generating function bound used to obtain the bounded-reward version.
