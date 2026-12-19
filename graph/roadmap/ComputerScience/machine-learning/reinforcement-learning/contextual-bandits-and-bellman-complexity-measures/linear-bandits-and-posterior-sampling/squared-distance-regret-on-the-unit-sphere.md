# Squared-distance regret on the unit sphere

**Lemma (Rusmevichientong and Tsitsiklis, proof of Lemma 2.2).** Let $r\ge 2$, let $z\in\mathbb R^r$ be nonzero, and let $u\in\mathbb R^r$ satisfy $\|u\|_2=1$. For the linear mean reward $v\mapsto\langle v,z\rangle$ on the unit sphere, the maximizing action is $u_*=z/\|z\|_2$. For any orthonormal family $s_1,\ldots,s_{r-1}$ in $\mathbb R^r$, the one-round regret satisfies

$$
\|z\|_2-\langle u,z\rangle
=\frac{\|z\|_2}{2}\|u-u_*\|_2^2
\ge \frac{\|z\|_2}{2}\sum_{k=1}^{r-1}\langle u-u_*,s_k\rangle^2.
$$

Expanding the squared distance between the two unit vectors gives the equality. The sum on the right is the squared norm of the orthogonal projection of $u-u_*$ onto the span of the $s_k$.

## Sources

- P. Rusmevichientong and J. N. Tsitsiklis, *Linearly parameterized bandits*, Mathematics of Operations Research 35(2), 395–411, 2010, Section 2, opening of the proof of Lemma 2.2 ([arXiv:0812.3465v2, p. 9](https://arxiv.org/pdf/0812.3465v2#page=9)). <https://doi.org/10.1287/moor.1100.0446>
