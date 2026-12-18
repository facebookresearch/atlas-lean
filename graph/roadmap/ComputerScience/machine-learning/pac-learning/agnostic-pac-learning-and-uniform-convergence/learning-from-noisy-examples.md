# Learning from noisy examples (random classification noise)

Angluin and Laird showed that random classification noise of any rate below one half can be tolerated: minimizing disagreements PAC learns every finite concept class, with sample size growing as the noise approaches one half.

**Theorem (Angluin–Laird, 1988).** In the random classification noise model, each example $(x, c(x))$ with $x \sim D$ has its label flipped independently with probability $\eta$, where $0 \le \eta \le \eta_b < 1/2$ and $\eta_b$ is known to the learner. Let $C$ be a finite concept class. There is an absolute constant $K$ such that for all $0 < \varepsilon, \delta < 1$, a hypothesis $h \in C$ minimizing the number of disagreements with a sample of size

$$
m \ge \frac{K}{\varepsilon^2 (1 - 2\eta_b)^2} \ln \frac{|C|}{\delta}
$$

has $\Pr_{x \sim D}[h(x) \ne c(x)] \le \varepsilon$ with probability at least $1 - \delta$, for every target $c \in C$ and distribution $D$.

## Expansion

A hypothesis $h$ with error $\mathrm{err}(h)$ under the noiseless distribution disagrees with a noisy example with probability $\eta + (1 - 2\eta)\,\mathrm{err}(h)$, so the target has expected disagreement rate $\eta$ while every $\varepsilon$-bad hypothesis has rate at least $\eta + (1 - 2\eta)\varepsilon$. Hoeffding's inequality and a union bound over $C$ show that with the stated sample size every bad hypothesis has more empirical disagreements than the target.

Key unstated prerequisites needed before this node is ready for formalization:

- The random classification noise model with a known upper bound $\eta_b$ on the noise rate.
- Hoeffding's inequality and the union bound over a finite hypothesis class.

## Depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)
- [Statistical-query learning implies noise-tolerant PAC learning](../statistical-query-learning-implies-noise-tolerant-pac-learni.md)

## Sources

- D. Angluin and P. Laird, "Learning from noisy examples", Machine Learning 2(4) (1988), 343–370, [doi:10.1023/A:1022873112823](https://doi.org/10.1023/A:1022873112823) (main theorem, stated in the abstract and introduction).
