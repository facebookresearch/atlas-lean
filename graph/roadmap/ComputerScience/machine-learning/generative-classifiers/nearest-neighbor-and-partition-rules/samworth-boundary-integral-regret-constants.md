# Samworth's boundary-integral regret constants

**Definition (Samworth, Section 2, (2.3)).** In dimension $d\ge 1$, assume Samworth's conditions (A.1)–(A.4). The neighbour ordering, the balls in (A.3), and the unit-ball moments in the local vote-bias coefficient $a$ all use the same fixed norm $\|\cdot\|$ from the regularity conditions. Let $\eta(x)=\mathbb P(Y=1\mid X=x)$ and let $\mathcal S=\{x\in\mathcal R:\eta(x)=1/2\}$ be the Bayes boundary in the classification region $\mathcal R$. Write $d\operatorname{Vol}_{d-1}$ for the volume measure induced on $\mathcal S$ by Euclidean space and $\|\nabla\eta(x)\|_2$ for the Euclidean gradient length. With $\bar f=\pi f_1+(1-\pi)f_2$ the mixture density near $\mathcal S$ ($\pi=\mathbb P(Y=1)$ and $f_r$ is the density conditional on $Y=r$), define the variance and squared-bias regret constants by

$$
B_1=\int_{\mathcal S}\frac{\bar f(x)}{4\|\nabla\eta(x)\|_2}\,d\operatorname{Vol}_{d-1}(x),\qquad
B_2=\int_{\mathcal S}\frac{\bar f(x)a(x)^2}{\|\nabla\eta(x)\|_2}\,d\operatorname{Vol}_{d-1}(x).
$$

Here $B_1>0$ and $B_2\ge 0$, with $B_2=0$ exactly when $a$ vanishes identically on $\mathcal S$.

## Depends on

- [Samworth's regularity conditions for nearest neighbour regret](samworth-nearest-neighbour-regularity-conditions.md)
- [Samworth's local vote-bias coefficient](samworth-local-vote-bias-coefficient.md)

## Sources

- R. J. Samworth, *Optimal weighted nearest neighbour classifiers*, Annals of Statistics 40(5) (2012), Section 2, norm convention and condition (A.3), p. 2738; equations (2.2)–(2.3) and the paragraph immediately following (2.3), p. 2740. <https://doi.org/10.1214/12-AOS1049>
