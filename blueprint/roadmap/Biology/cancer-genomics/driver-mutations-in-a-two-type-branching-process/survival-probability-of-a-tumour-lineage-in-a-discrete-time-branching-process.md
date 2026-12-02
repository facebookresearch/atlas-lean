# Survival probability of a tumour lineage in a discrete-time branching process

Model tumour growth as a discrete-time Galton–Watson process in which, at each time step, every cell independently either divides into two daughters with probability $(1+a)/2$ or dies with probability $(1-a)/2$, where the growth coefficient $a$ is the division probability minus the death probability per step. For every $0 < a < 1$, the lineage of a single cell goes extinct with probability $(1-a)/(1+a)$ and survives forever with probability

$$P_{\mathrm{surv}}(a) = 1 - \frac{1-a}{1+a} = \frac{2a}{1+a}.$$

Moreover $P_{\mathrm{surv}}(a)/a \to 2$ as $a \to 0^+$, so that $P_{\mathrm{surv}}(a) \approx 2a$ for $a \ll 1$.

## Depends on

- [Extinction probability of a Galton–Watson process](../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)

## Proof depends on

- [Extinction probability is the least fixed point](../../../Probability/branching-processes/galton-watson-process/is-least-extinction-prob.md)

## Proof sketch

Let $q$ be the extinction probability of the lineage of a single cell. It is the least root in $[0,1]$ of $q = \frac{1-a}{2} + \frac{1+a}{2} q^2$, the fixed-point equation of the offspring generating function. The roots are $q = 1$ and $q = (1-a)/(1+a)$, and for $0 < a < 1$ the second lies in $(0,1)$, so $q = (1-a)/(1+a)$ and $P_{\mathrm{surv}}(a) = 1 - q = 2a/(1+a)$. Hence $P_{\mathrm{surv}}(a)/a = 2/(1+a) \to 2$ as $a \to 0^+$.

## Remarks

Reiter et al. study a two-type version of this process. When a resident cell, of growth coefficient $a$, divides, one of its two daughters receives an additional driver mutation with probability $u$; mutant cells divide with probability $(1+b)/2$ and die with probability $(1-b)/2$. In their exponential version $a$ and $b$ are constant, with $0 < a < b \le 1$; in their density-limited, or logistic, version the resident growth coefficient at tumour size $X$ is $a(1 - X/K)$, but not less than $-1$, while $b$ stays constant. They find (Results, first paragraph) that for small $u$, and large carrying capacity $K$ under the density limit, the additional driver has no effect on the survival probability of the tumour, because the mutation "generally occurs when the number of cells in the tumor is $\sim 1/u$ (or $K$, in the logistic model when $K < 1/u$) and there is no longer a chance for extinction".

In the exponential version this holds in the limit $u \to 0$, not for fixed $u > 0$. A tumour started by one resident cell dies out with probability $q_u$, the least root in $[0,1]$ of

$$q = \frac{1-a}{2} + \frac{1+a}{2}\Bigl((1-u)\,q^2 + u\,q\,\frac{1-b}{1+b}\Bigr),$$

where $(1-b)/(1+b)$ is the extinction probability of a mutant's lineage. The right-hand side exceeds $q$ at $q = 0$ and, for $0 < u \le 1$, falls below it at $q = (1-a)/(1+a)$, since $(1-b)/(1+b) < (1-a)/(1+a)$. So for every $0 < u \le 1$ the tumour survives with probability $1 - q_u > 2a/(1+a)$. As $u \to 0$, $q_u \to (1-a)/(1+a)$, since at $u = 0$ the two roots $(1-a)/(1+a)$ and $1$ are distinct, so $1 - q_u \to 2a/(1+a)$.

In the density-limited version without mutation ($u = 0$), all cells die in the step after the tumour reaches $K(1 + 1/a)$ cells, so it stays below $2K(1 + 1/a)$ cells; since each cell dies with probability at least $(1-a)/2$ in every step, the tumour dies out with probability 1. The statement above takes $a$ constant.

## Sources

- J. G. Reiter, I. Bozic, B. Allen, K. Chatterjee, M. A. Nowak, "The effect of one additional driver mutation on tumor progression", *Evolutionary Applications* 6(1) (2013), 34–45, <https://doi.org/10.1111/eva.12020> (PMC3567469). Materials and methods, "The model"; Results, second paragraph (the survival probability) and first paragraph (the additional driver, see Remarks).
- I. Bozic, T. Antal, H. Ohtsuki, et al., "Accumulation of driver and passenger mutations during tumor progression", *Proc. Natl. Acad. Sci. USA* 107 (2010), 18545–18550, <https://doi.org/10.1073/pnas.1010978107>.
