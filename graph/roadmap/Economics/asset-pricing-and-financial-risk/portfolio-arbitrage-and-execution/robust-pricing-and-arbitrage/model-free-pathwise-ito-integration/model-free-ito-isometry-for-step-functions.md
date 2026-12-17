# Model free Itô isometry for step functions

For the [superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md), let $F_t = \sum_{n \ge 0} F_n 1_{[\tau_n, \tau_{n+1})}(t)$ be a step function, with stopping times $0 = \tau_0 < \tau_1 < \cdots$, all but finitely many equal to $\infty$ at each path, and $\mathcal F_{\tau_n}$-measurable $F_n$, and let $(F \cdot S)_t = \sum_n F_n S_{\tau_n \wedge t, \tau_{n+1} \wedge t}$. Then for all $a, b, c > 0$,

$$\bar P\big(\{\|F \cdot S\|_\infty \ge ab\sqrt c\} \cap \{\|F\|_\infty \le a\} \cap \{\langle S\rangle_T \le c\}\big) \le 2\exp\big(-b^2/(2d)\big).$$

## Depends on

- [Superhedging outer measure on price paths](superhedging-outer-measure-on-price-paths.md)

## Proof route

Stop at the first time $|F| \ge a$ and refine the partition of the step function by the stopping times $\sigma^{n,i}_k$, along which each coordinate of $S$ moves by exactly $2^{-n}$. Along this refinement, exponential processes of the form

$$\exp(\lambda (F \cdot S) - \frac{\lambda^2}{2}a^2 d\,(\text{discrete quadratic variation}))$$

are bounded by nonnegative wealth processes of simple strategies, by a pathwise Hoeffding inequality. On the event in question their running maximum exceeds $\frac12\exp(\lambda ab\sqrt c - \frac{\lambda^2}{2}ca^2d)$ in the limit, and the choice $\lambda = b/(a\sqrt{cd})$ gives the bound.

## Sources

- N. Perkowski and D. J. Prömel, "Pathwise stochastic integrals for model free finance", *Bernoulli* 22(4):2486–2520, 2016, <https://doi.org/10.3150/15-BEJ735>, read from the ISI/BS electronic reprint arXiv:1311.6187v4, which differs from the original only in pagination and typographic detail: Section 3, Lemmas 3.3 and 3.4 with the proof of Lemma 3.4; Appendix A, the pathwise Hoeffding inequality.
