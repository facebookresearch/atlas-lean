# Passing a limit through a function continuous at the limit

Let $G, H \subseteq \mathbb{C}$, let $g : G \to \mathbb{C}$ have all its values in $H$, and let $f : H \to \mathbb{C}$. Let $z_0 \in \mathbb{C}$ be an accumulation point of $G$: for every $r > 0$ some $z \in G$ satisfies $0 < |z - z_0| < r$. Let $w_0 \in H$ be the limit of $g$ as $z \to z_0$, meaning that for every $\varepsilon > 0$ there is $\delta > 0$ with $|g(z) - w_0| < \varepsilon$ for all $z \in G$ with $0 < |z - z_0| < \delta$. Suppose that $f$ is continuous at $w_0$: for every $\varepsilon > 0$ there is $\eta > 0$ with $|f(w) - f(w_0)| < \varepsilon$ for all $w \in H$ with $|w - w_0| < \eta$. Then $f(w_0)$ is the limit of $f \circ g$ as $z \to z_0$ in the same sense:

$$\lim_{z \to z_0} f(g(z)) = f(w_0).$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Proposition 2.1.11 and its proof, §2.1, p. 25; accumulation points are Definition 1.4.2(c), §1.4, p. 12, limits Definition 2.1.2, §2.1, p. 22, and continuity at a point Definition 2.1.8, §2.1, p. 24.
