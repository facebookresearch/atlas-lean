# Angluin-Laird learning under random classification noise

Under random classification noise of rate below a known bound $\eta_b < 1/2$, minimizing disagreements over a finite class PAC learns it with a sample size inflated by $(1-2\eta_b)^{-2}$.

Let $C$ be a finite class of concepts $c : X \to \{0,1\}$, $P$ a distribution on $X$, $c^\star \in C$ the target, and let each example be $(x, \tilde y)$ with $x \sim P$ and $\tilde y = c^\star(x)$ with probability $1 - \eta$ and $\tilde y = 1 - c^\star(x)$ with probability $\eta$, independently across examples, where $0 \le \eta \le \eta_b < 1/2$ and $\eta_b$ is known. For $h \in C$ let $\operatorname{err}_P(h) = P(h \ne c^\star)$.

**Theorem (Angluin-Laird).** For $\varepsilon, \delta \in (0,1)$, if

$$
m \ge \frac{2}{\varepsilon^{2} (1 - 2\eta_b)^{2}} \ln\frac{2|C|}{\delta},
$$

then any $h \in C$ minimizing the number of disagreements with the $m$ noisy examples satisfies $\operatorname{err}_P(h) \le \varepsilon$ with probability at least $1 - \delta$. The proof uses only that the expected noisy disagreement rate of $h$ equals $\eta + (1 - 2\eta)\operatorname{err}_P(h)$.

## Expansion

Compute the expected noisy disagreement rate $\eta + (1-2\eta)\operatorname{err}_P(h)$, which separates hypotheses with error at least $\varepsilon$ from the target by a gap $(1-2\eta)\varepsilon \ge (1-2\eta_b)\varepsilon$. Hoeffding's inequality applied to each of the $|C|$ empirical disagreement rates at accuracy half that gap, together with a union bound, shows the empirical minimizer has error at most $\varepsilon$. A good expansion adds a page for the random classification noise model and the disagreement-rate identity.

## Depends on

- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Every nonempty finite class is PAC learnable](../../occam-bound-for-consistent-learners/is-paclearnable-of-finite.md)

## Sources

- Dana Angluin, Philip Laird, *Learning from noisy examples*, Machine Learning 2(4) (1988), Section 2, theorem on minimizing disagreements under classification noise. <https://doi.org/10.1007/bf00116829>
