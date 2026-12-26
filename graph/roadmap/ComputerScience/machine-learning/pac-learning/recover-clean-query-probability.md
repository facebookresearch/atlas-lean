# Recovering a clean query probability from noisy labels

Let $X$ be a nonempty measurable space with probability distribution $\mathcal D$, let $f:X\to\{0,1\}$ be a measurable target, and let $\chi:X\times\{0,1\}\to\{0,1\}$ be a measurable test. Draw $x\sim\mathcal D$, and let $Y$ be the label obtained by flipping $f(x)$ with probability $\eta$, independently of $x$, where $0\le\eta<1/2$. Write $Q=\Pr[\chi(x,Y)=1]$, $a=\Pr[\chi(x,0)\ne\chi(x,1)]$, and $b=\Pr[\chi(x,0)=\chi(x,1)=1]$. Then the clean test probability is

$$
\Pr[\chi(x,f(x))=1]=\frac{Q-\eta a-2\eta b}{1-2\eta}.
$$

Here $a$ and $b$ use only the input marginal of the noisy example pair $(x,Y)$; neither is a conditional probability.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Kearns, "Efficient Noise-Tolerant Learning from Statistical Queries", Journal of the ACM 45(6) (November 1998), 983–1006, Section 5, Lemma 2, pp. 990–992, equation (4). https://homepages.math.uic.edu/~lreyzin/papers/kearns98.pdf
