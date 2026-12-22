# Wright–Fisher model with a geometric seed bank

Let $N,M$ be positive integers and let $c$ be an integer with $0\le c\le\min(N,M)$. Put $\varepsilon=c/N$ and $\delta=c/M$. The population has $N$ active individuals and $M$ dormant individuals, each of type $a$ or $A$.

In each discrete generation:

- The active individuals produce $N-c$ active offspring by [multinomial](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md) sampling with equal parental weights.
- A uniformly chosen sample of $c$ dormant individuals, taken without replacement, becomes active and leaves the seed bank.
- The active individuals produce $c$ new dormant individuals by multinomial sampling with equal parental weights.
- The remaining $M-c$ dormant individuals stay in the seed bank.

Offspring inherit their parent's type. The mechanism is repeated independently in successive generations. The active population in the next generation consists of the $N-c$ active offspring and the $c$ germinating individuals.

Let $\xi_k(i)$ be the type of active individual $i\in\{1,\ldots,N\}$ and let $\eta_k(j)$ be the type of dormant individual $j\in\{1,\ldots,M\}$ in generation $k\in\mathbb N_0=\{0,1,\ldots\}$. Given initial type configurations, the type-configuration process is the discrete-time Markov chain $(\xi_k,\eta_k)_{k\ge0}$. Its allele-frequency process is $(X_k^N,Y_k^M)_{k\ge0}$, where

$$
X_k^N=\frac1N\sum_{i=1}^N\mathbf1_{\{\xi_k(i)=a\}},
\qquad
Y_k^M=\frac1M\sum_{j=1}^M\mathbf1_{\{\eta_k(j)=a\}}.
$$

Here $\mathbf1_{\{H\}}$ is $1$ when $H$ holds and $0$ otherwise. The state space of the frequency process is $I^N\times I^M$, with

$$
I^L=\{0,1/L,\ldots,1\}
$$

for a positive integer $L$. Write $\mathbb P_{x,y}$ and $\mathbb E_{x,y}$ for its law and expectation when $(X_0^N,Y_0^M)=(x,y)\in I^N\times I^M$.

## Depends on

- [Multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Ann. Appl. Probab. 26(2) (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, <https://arxiv.org/abs/1411.4747>, Section 2.1, Definition 2.1 and the allele-frequency definitions immediately following it.
