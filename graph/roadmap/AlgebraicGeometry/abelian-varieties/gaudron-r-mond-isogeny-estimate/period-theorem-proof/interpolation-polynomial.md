# Bounds for the interpolation polynomial

Let $S$ be a positive integer and

$$P = \prod_{j = 1 - S}^{S - 1} (X - j) \in \mathbb{Z}[X].$$

Then:

1. $P(S) = (2S - 1)! = -P(-S)$.
2. If $t \in \mathbb{R}$ and $\lvert t \rvert \le S$, then $\lvert P(t) \rvert \ge (S - 1)!^2
   \pi^{-1} \lvert \sin(\pi t) \rvert$.
3. If $z \in \mathbb{C}$ and $\min(\lvert z \rvert, 2 \lvert z - 1 \rvert, 2 \lvert z + 1 \rvert)
   \le 1$, then $\lvert P(z) \rvert \le (S - 1)!^2 \pi^{-1} \operatorname{sh}(\pi)$.
4. If $k \in \mathbb{Z}$ and $\rho \in \mathbb{R}_{\ge 0}$, then the minimum of $\lvert P(z) \rvert$
   over the circle $\lvert z - k \rvert = \rho$ is $\min\bigl(\lvert P(k + \rho) \rvert, \lvert P(k -
   \rho) \rvert\bigr)$.

This is Lemme 5.2 of Gaudron and Rémond, the preliminary lemma of the [analytic interpolation
lemma](analytic-interpolation.md). Their proof (p. 15): write $P(X) = X \prod_{j = 1}^{S - 1} (X^2 -
j^2) = (S - 1)!^2\, X \prod_{j = 1}^{S - 1} (X^2 / j^2 - 1)$ and use the product formulas $\sin \pi
t = \pi t \prod_{j \ge 1} (1 - t^2/j^2)$ and $\operatorname{sh} \pi = \pi \prod_{j \ge 1} (1 +
1/j^2)$. Item 2 reduces to $\prod_{j \ge S} \lvert 1 - t^2/j^2 \rvert \le 1$. For item 3 it suffices
to show $\lvert z \rvert \prod_{j = 1}^{S - 1} \lvert 1 - z^2/j^2 \rvert \le \prod_{j \ge 1} (1 +
1/j^2)$, clear for $\lvert z \rvert \le 1$; by symmetry let $\lvert z - 1 \rvert \le 1/2$, so that
$\lvert z \rvert \lvert 1 - z^2 \rvert \le (3/4) \lvert 1 + z \rvert \le 15/8 \le 2$, and $\lvert 1 -
z^2/j^2 \rvert \le 1 + 1/j^2$ for $j \ge 2$, which amounts to $\lvert z \rvert^4 - 1 \le 2 j^2 (1 +
\operatorname{Re}(z^2))$, true as $\lvert z \rvert^4 \le (3/2)^4 \le 8$ and $\lvert \arg z \rvert \le
\pi/4$. For item 4, with $x = \operatorname{Re}(z - k)$, $\lvert P(z) \rvert^2 = \prod_{j = k - S +
1}^{k + S - 1} (j^2 + \rho^2 + 2 j x)$; split the indices $E$ into $F = \{ j \in E : -j \in E \}$ and
$G = E \setminus F$: the product over $G$ is monotone in $x$, and the product over $F$ is $\rho^2
\prod_{j \in F, j \ge 1} ((j^2 + \rho^2)^2 - 4 j^2 x^2)$, an even function minimal at $x = \pm
\rho$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Lemme 5.2 and its proof, p. 15.
