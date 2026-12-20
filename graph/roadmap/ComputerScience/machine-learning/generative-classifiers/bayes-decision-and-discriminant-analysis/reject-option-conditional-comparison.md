# Conditional excess risk for each reject-option action

Let $0<d<1/2$ and $p\in[0,1]$. For a threshold $0<\delta\le 1-d$ and an action
$b\in\{-1,\mathrm r,1\}$, put

$$
\xi(p)=\min\{p,d,1-p\},\qquad \xi_b(p)=c_b(p)-\xi(p).
$$

The costs $c_b(p)$ in action order are $p,d,1-p$. For the generalized hinge risk
$C_p(z)=p\phi_d(z)+(1-p)\phi_d(-z)$ define

$$
H(p)=\inf_{z\in\mathbb R}C_p(z),\qquad H_b(p)=\inf_{z:\,b_\delta(z)=b}C_p(z).
$$

The three score regions in the second infimum are $(-\infty,-\delta)$, $[-\delta,\delta]$ and
$(\delta,\infty)$, respectively. For every action the following bounds hold:

$$
\begin{aligned}
(\delta/d)\,\xi_b(p)&\le H_b(p)-H(p) &&(0<\delta\le 1/2),\\
\xi_b(p)&\le H_b(p)-H(p) &&(d\le\delta\le 1-d).
\end{aligned}
$$

## Depends on

- [Risk of a binary score with a reject option](binary-reject-option-risk.md)
- [Generalized hinge loss for classification with rejection](generalized-hinge-loss.md)
- [Conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [Optimal conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/opt-risk.md)

## Proof depends on

- [Minimum of the conditional generalized hinge risk](conditional-generalized-hinge-minimum.md)

## Sources

- P. L. Bartlett and M. H. Wegkamp, [*Classification with a Reject Option using a Hinge Loss*](https://jmlr.org/papers/volume9/bartlett08a/bartlett08a.pdf), Journal of Machine Learning Research 9 (2008), §2, definitions before Proposition 4, p. 1827; Appendix A, pp. 1836–1838, action-by-action inequalities as proved, and their use in the proof of Theorem 2, p. 1828.
