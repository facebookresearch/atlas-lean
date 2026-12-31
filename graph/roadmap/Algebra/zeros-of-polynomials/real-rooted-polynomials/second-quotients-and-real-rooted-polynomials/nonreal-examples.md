# Nonreal roots near the lower bounds

Fix an integer $n\ge1$ and a real number $\varepsilon>0$. There exists a real polynomial of degree $2n$ with nonzero coefficients and nonreal roots such that $|q_k|>b_{2n}-\varepsilon$ for every $2\le k\le2n$. There also exists a real polynomial of degree $2n+1$ with nonzero coefficients and nonreal roots such that $|q_k|>b_{2n}-\varepsilon$ for every $2\le k\le2n+1$.

These are separate existence assertions. The first shows that the even-degree real-rootedness threshold cannot be decreased. The second is a lower example for odd degree, not an assertion of optimality of $b_{2n+2}$.

## Depends on

- [Real-rooted polynomials](../is-real-rooted.md)
- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Finite thresholds for the second quotients](finite-thresholds.md)

## Proof depends on

- [Reducing the magnitude of the middle coefficient](reducing-the-magnitude-of-the-middle-coefficient.md): choose $\delta$ so that $b_{2n}(1-\delta)^2>b_{2n}-\varepsilon$.
- [Second quotients after adding a linear factor](second-quotients-after-adding-a-linear-factor.md): starting with this perturbed polynomial, choose $\eta$ small enough for both bounds to exceed $b_{2n}-\varepsilon$ before choosing $h$.

## Expansion

Compare the even construction and the scope of the odd assertion with Theorem 1.5
and §5 of Bielenova, Nazarenko and Vishnyakova. The odd construction keeps an
already nonreal root, not merely a multiple root.

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, [*A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*](https://arxiv.org/pdf/2207.08108v1), Math. Inequal. Appl. 26 (2023), 69–82; arXiv:2207.08108v1, §1, Theorem 1.5(ii), (iv), pp. 4–5; §5, p. 15, for the even-degree perturbation and the authors’ statement that the odd case follows analogously.
