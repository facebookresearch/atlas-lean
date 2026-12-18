# I.i.d. circular shotgun sampling model

Let $G$ and $L$ be positive integers, let $N$ be a nonnegative integer, and let $p=(p_1,p_2,p_3,p_4)$ be a [probability distribution](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\{A,C,G,T\}$.

A DNA sequence $s=s_1\cdots s_G$ has [independent](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md) letters with distribution $p$. Its indices are circular: $s_i=s_j$ whenever $i\equiv j\pmod G$.

A noiseless read is a length-$L$ substring. The $N$ reads are

$$
r_i=s[t_i,t_i+L-1],\qquad i=1,\ldots,N,
$$

where each starting location $t_i$ is uniform on $\{1,\ldots,G\}$ and starting locations are independent from one read to another. Here $s[a,b]$ denotes the substring with circular indices $a,\ldots,b$. Write $\mathcal R=\{r_1,\ldots,r_N\}$ for the reads.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

None.

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 2.1. <https://arxiv.org/abs/1203.6233>
