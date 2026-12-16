# Watson's lemma with complex exponents

Let $A:(0,\infty)\to\mathbb C$ be locally integrable, and suppose $\int_1^\infty|A(t)|e^{-\lambda_0t}\,dt<\infty$ for some real $\lambda_0$. Let $(\beta_m)_{m\ge0}$ be complex numbers with

$$-1<\operatorname{Re}\beta_0<\operatorname{Re}\beta_1<\operatorname{Re}\beta_2<\cdots,\qquad \operatorname{Re}\beta_m\to\infty,$$

and let $(b_m)_{m\ge0}$ be complex numbers such that, for every $N\ge0$,

$$A(t)-\sum_{m=0}^{N}b_m t^{\beta_m}=O\!\left(t^{\operatorname{Re}\beta_{N+1}}\right)\qquad(t\to0^+),$$

where $t^{\beta}=e^{\beta\log t}$ with the real logarithm. Then the Laplace transform $L(\lambda)=\int_0^\infty A(t)e^{-\lambda t}\,dt$ satisfies, for every $N\ge0$, as $\lambda\to+\infty$,

$$L(\lambda)-\sum_{m=0}^{N}b_m\,\Gamma(\beta_m+1)\,\lambda^{-(1+\beta_m)}=O\!\left(\lambda^{-(1+\operatorname{Re}\beta_{N+1})}\right),$$

with $\lambda^{-(1+\beta)}=e^{-(1+\beta)\log\lambda}$ and $\Gamma$ the complex gamma function, $\Gamma(s)=\int_0^\infty t^{s-1}e^{-t}\,dt$ for $\operatorname{Re}s>0$.

## Proof depends on

- [Big-O bound for a Laplace integral at a finite-order zero](laplace-integral-big-o-bound.md)
- [Change of variables in the Lebesgue integral on the line](../../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 4, §4.2, Proposition 4.7 (Watson's lemma) and its proof, printed pp. 118–119, with Lemma 4.3, printed p. 109, and the exponential tail estimate of Remark 4.2, printed p. 108. The truncation convention is the next-scale remainder in §1.1, Eq. (1.2), p. 22 of the linked July 2023 author PDF. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
