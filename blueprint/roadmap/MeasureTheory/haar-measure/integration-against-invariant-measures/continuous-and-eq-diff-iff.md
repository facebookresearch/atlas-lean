# Moret-Bailly's lemma on cubist cocycles

Let $G$ be a compact commutative topological
group, written additively, $\mu$ its Haar measure of total mass $1$, $n$ a natural number, and
$\psi \colon G^{n+1} \to \mathbb{R}$ a continuous function which is a $2$-cocycle in each pair of
variables (`IsPairwiseCocycle`). Then a function $\varphi \colon G \to \mathbb{R}$ is continuous
with $\psi = \mathcal{D}_{n+1}(\varphi)$ if and only if, for all $x \in G$,

$$\varphi(x) = (-1)^n \int_{G^n} \psi(x, u_1, \dots, u_n) \, d\mu(u_1) \cdots d\mu(u_n),$$

as an iterated integral, innermost over $u_1$. So there is a unique continuous
$\varphi$ with $\psi = \mathcal{D}_{n+1}(\varphi)$, and it is given by this formula.

This is Lemma 1.1.4 of Chapter II, with the formula (1.1.4.1), pp. 43–44, of L. Moret-Bailly,
*Pinceaux de variétés abéliennes*, Astérisque 129 (1985), whose $n \ge 2$ is $n + 1$ here; the
case $n = 0$ of one variable is included.
