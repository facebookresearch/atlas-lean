# Ratio of successive line-of-descent coefficients

Fix real numbers $\theta>0$ and $t>0$. For the alternating expansion of the entrance probabilities, let $b_0(0)=1$ and, for nonnegative integers $k\ge m$ with $k>0$, set

$$b_k(m)=\frac{(\theta+2k-1)\Gamma(\theta+m+k-1)}{\Gamma(\theta+m)m!(k-m)!}e^{-k(k+\theta-1)t/2},$$

where $\Gamma(x)=\int_0^\infty s^{x-1}e^{-s}\,ds$ for $x>0$. Write $R_m(k)=b_{k+1}(m)/b_k(m)$ for integers $k\ge m\ge0$. Then

$$R_m(k)=\begin{cases}(\theta+1)e^{-\theta t/2},&k=m=0,\\[4pt]\dfrac{(\theta+m+k-1)(\theta+2k+1)}{(k-m+1)(\theta+2k-1)}e^{-(2k+\theta)t/2},&k\ge1.\end{cases}$$

## Depends on

- [Finite and entrance transition probabilities for the mutation line-count process](transition-probabilities-q-theta-n-t-of-the-non.md)

## Proof depends on

None.

## Sources

- P. A. Jenkins and D. Spanò, "Exact simulation of the Wright–Fisher diffusion", Annals of Applied Probability 27 (2017), 1478–1509, doi:10.1214/16-AAP1236; arXiv:1506.06998v4, Section 2.2, equation (5), and Section 8, proof of Proposition 1, equation (26).
