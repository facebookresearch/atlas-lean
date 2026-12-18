# Polynomial-time learning of halfspaces with random classification noise

Blum, Frieze, Kannan and Vempala gave the first polynomial-time distribution-free algorithm for learning linear threshold functions under random classification noise of any rate below one half.

**Theorem (Blum–Frieze–Kannan–Vempala, 1998).** Let $c(x) = \mathrm{sign}(\langle w, x \rangle - \theta)$ be a linear threshold function on $\mathbb{R}^n$ with points given in $b$-bit rational coordinates, and let examples be drawn from an arbitrary distribution $D$ on $\mathbb{R}^n$ with labels flipped independently with probability $\eta < 1/2$. There is an algorithm that, for all $0 < \varepsilon, \delta < 1$, outputs with probability $1 - \delta$ a hypothesis (a decision list of halfspaces) with error at most $\varepsilon$ with respect to the noiseless labels, running in time polynomial in $n$, $b$, $1/\varepsilon$, $\log(1/\delta)$ and $1/(1 - 2\eta)$.

## Expansion

The perceptron converges quickly when the data has a large margin. The authors show that every distribution can be decomposed, after removing points with very large norm and applying a linear transformation found by an outlier-removal lemma, into a part on which some halfspace has margin $1/\mathrm{poly}$ relative to the data; a statistical-query version of the perceptron update (an average of labelled points among the misclassified region) is robust to classification noise. Repeating on the remaining mass produces a decision list.

Key unstated prerequisites needed before this node is ready for formalization:

- Outlier removal: a linear map after which no direction has projection much larger than its variance on most of the mass.
- Statistical-query simulation of the perceptron and its tolerance to random classification noise.

## Depends on

- [Statistical-query learning implies noise-tolerant PAC learning](../statistical-query-learning-implies-noise-tolerant-pac-learni.md)

## Proof depends on

- [Statistical-query learning implies noise-tolerant PAC learning](../statistical-query-learning-implies-noise-tolerant-pac-learni.md)
- [The perceptron converges](../../online-learning-and-boosting/perceptron/train-converges.md)

## Sources

- A. Blum, A. Frieze, R. Kannan and S. Vempala, "A polynomial-time algorithm for learning noisy linear threshold functions", Algorithmica 22(1–2) (1998), 35–52, [doi:10.1007/PL00013833](https://doi.org/10.1007/PL00013833) (main theorem, stated in the abstract and introduction).
