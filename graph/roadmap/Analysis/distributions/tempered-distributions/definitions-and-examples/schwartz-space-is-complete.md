# The Schwartz space is complete

Give the Schwartz space $\mathcal S(\mathbb R^n)$ its topology, defined by the quantities $p_{\alpha,\beta}(\varphi)=\sup_{x\in\mathbb R^n}|x^\alpha\partial^\beta\varphi(x)|$, $\alpha,\beta\in\mathbb Z_+^n$. Then $\mathcal S(\mathbb R^n)$ is complete: let $(\varphi_k)$ be a sequence in $\mathcal S(\mathbb R^n)$ that is Cauchy for every $p_{\alpha,\beta}$, so that for all multi-indices $\alpha,\beta$ and every $\varepsilon>0$ there is $K$ with $p_{\alpha,\beta}(\varphi_j-\varphi_k)<\varepsilon$ for all $j,k\ge K$. Then there is $\varphi\in\mathcal S(\mathbb R^n)$ with $p_{\alpha,\beta}(\varphi_k-\varphi)\to 0$ as $k\to\infty$ for all multi-indices $\alpha,\beta$.

## Depends on

- [Schwartz functions and their seminorm topology](schwartz-space.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Expansion

Attach completeness of bounded continuous complex-valued functions in the supremum norm, used in Hunter–Nachtergaele, Proposition 11.3, p. 290.

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, author-hosted chapter: [Chapter 11, Proposition 11.3, p. 290](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=4).
