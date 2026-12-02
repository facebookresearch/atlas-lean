# The case split behind the bound for the mean of the essential minima

**The case split behind the bound for the mean of the essential minima** (Gaudron and
Rémond, proof of Corollaire 4.6). Let $g \ge 1$ be an integer and $S$, $R$, $x$, $h$, $D$ real
numbers, and put $M = \max(1, h, \log D)$. Assume

* $S \le R \le 11 M$, and
* $S \le 23 g^{2g+6} x M$ whenever $g = 1$ or $x \le 1/2141$.

Then

$$S \le 23\, g^{2g+6}\, x \max(1, h, \log D).$$

The case split uses both hypotheses. If $x \ge 11/(23 g^{2g+6})$, the first gives
$S \le 11 M \le 23 g^{2g+6} x M$. Otherwise $g = 1$ or, for $g \ge 2$,
$x < 11/(23 g^{2g+6}) \le 1/2141$, since $23 g^{2g+6} \ge 23 \cdot 2^{10} = 23552
\ge 11 \cdot 2141$, and the second applies; this comparison is tightest at $g = 2$, where
$23 \cdot 2^{10} / 11 \approx 2141.09$. The second hypothesis alone does not give the bound: for
$g = 2$, $x = 1/1024$, $h = 0$, $D = 1$ and $S = 24$ it holds vacuously, while
$23 g^{2g+6} x M = 23$.

**Remark.** In the proof of Gaudron and Rémond's Corollaire 4.6, $(A, L)$ is a polarized abelian
variety of dimension $g$ over a number field $k$; $S$ and $R$ are the means, over the complex
embeddings $\sigma$ of $k$, of the $\delta(A_\sigma, L_\sigma)^{-2}$ and of the
$\rho(A_\sigma, L_\sigma)^{-2}$; $x$ is the minimum of their degree ratios $x(B)$ over the abelian
subvarieties $B \ne A_\sigma$ (§4.2); $h = h(A)$ and $D = \deg_L A$. There $S \le R$ follows from
$\rho(A_\sigma, L_\sigma) \le \delta(A_\sigma, L_\sigma)$, the bound $R \le 11 M$ is the matrix
lemma for polarized abelian varieties (their Proposition 3.6, p. 10), and the conditional bound
comes from their key theorem (Théorème 4.5, p. 13) with the constant $23$, applied to abelian
subvarieties $B[\sigma]$ of $A_\sigma$ with $x(B[\sigma]) = x$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, Proposition 3.6, p. 10, and §4.2, Théorème 4.5, Corollaire 4.6 and its proof, p. 13.
