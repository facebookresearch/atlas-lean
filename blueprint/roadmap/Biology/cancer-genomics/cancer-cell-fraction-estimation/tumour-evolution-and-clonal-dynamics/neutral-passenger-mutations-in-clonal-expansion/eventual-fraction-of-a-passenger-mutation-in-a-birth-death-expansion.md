# Eventual fraction of a passenger mutation in a birth–death expansion

Let $0 \le d < b$ be the per-cell death and birth rates of a supercritical linear birth–death process, write $\delta = d/b$, and let $z \ge 1$ count the other cells present when a neutral mutation with a surviving lineage arises. In the large-time model, the number $i$ of the $z$ other lineages that survive has law $\mathrm{Binomial}(z, 1-\delta)$; given $i = 0$ the eventual fraction of mutant cells is $x = 1$, and given $i \ge 1$ it is $x = V_0/(V_0 + V_1 + \dots + V_i)$ for independent exponential $V_0, \dots, V_i$ of rate $(b-d)/b$. Let $\mu$ be the law of $x$, and put $f_z(\alpha) = z(1-\delta)\bigl(1-\alpha(1-\delta)\bigr)^{z-1}$.

**Law.** $\mu$ is the law with an atom of mass $\delta^z$ at $1$ and density $f_z$ on $(0, 1]$. The exponential law of rate $(b-d)/b$ has mean $b/(b-d)$, and given $i \ge 1$ the fraction $x$ has law $\mathrm{Beta}(1, i)$.

**Extinction.** If $p(t)$ is the probability that the lineage of one cell is extinct by time $t$, then $p(t)^z \to \delta^z$ as $t \to \infty$.

**Distribution.** For $0 \le \alpha < 1$,

$$\Pr[x \le \alpha] = \sum_{i=1}^{z}\binom{z}{i}(1-\delta)^i\delta^{z-i}\bigl(1-(1-\alpha)^i\bigr) = 1 - \bigl(1-\alpha(1-\delta)\bigr)^z;$$

$\Pr[x = 1] = \delta^z$ and $\Pr[x \le 1] = 1$; and on $0 < \alpha < 1$ the distribution function $\alpha \mapsto \Pr[x \le \alpha]$ has derivative $f_z(\alpha)$.

**Mean.**

$$\mathbb E[x] = \delta^z + \int_0^1 \alpha f_z(\alpha)\,d\alpha = \frac{1-\delta^{z+1}}{(1-\delta)(z+1)}.$$

For $\delta = 0$ it is $1/(z+1)$; as a function of $\delta \in [0, 1)$ it is strictly increasing and tends to $1$ as $\delta \to 1$.

**Inverse problem.** For $0 < \alpha < 1$, put $q = 1 - \alpha(1-\delta)$. Over real $t > 0$, the likelihood $L(t) = (1-\delta)\,t\,q^{t-1}$ is maximal at $\hat z_{\mathrm{ML}} = -1/\log q$, which is strictly increasing in $\delta \in [0, 1)$. For $0 < v < 1$, the product $v(1-v)^{t-1} L(t)$ of the geometric prior and the likelihood is maximal over real $t > 0$ at $\hat z_{\mathrm{MAP}} = -1/\bigl(\log(1-v) + \log q\bigr)$, which tends to $\hat z_{\mathrm{ML}}$ as $v \to 0$.

## Remarks

In the source (Methods, "Eventual fraction and time of appearance", Eqs (8)–(17)), the probability that exactly $i$ of the $z$ non-mutant cells have a surviving lineage is $\binom{z}{i}(1-\delta)^i\delta^{z-i}$ (Eq. (8)), and for large $t$, measured from the mutant's appearance, the non-mutant and mutant populations are approximately $e^{(b-d)t}(V_1 + \dots + V_i)$ and $e^{(b-d)t}V$, with independent exponential $V, V_j$ of mean $b/(b-d)$ (Eqs (9)–(10)). It states $\Pr[x \le \alpha \mid z] \approx \sum_{i=1}^{z}\binom{z}{i}(1-\delta)^i\delta^{z-i}(1-(1-\alpha)^i) = 1 - (1-\alpha+\delta\alpha)^z$ for $0 < \alpha < 1$ (Eqs (11)–(12)), the density $f_z$ (Eq. (14)) and the mean (Eq. (15)), all as approximations for large times; the theorem states them exactly for the large-time model. The source's estimates maximize $f_z(\alpha)$ over $z$ (Eq. (16)) and $p(z) f_z(\alpha)$ for the prior $p(z) = v(1-v)^{z-1}$, with $v$ the small probability that the mutation arises at a division (Eq. (17)); the theorem maximizes over real $t > 0$, and $L(z) = f_z(\alpha)$ at every natural $z \ge 1$.

Here $\delta$ is the extinction probability of a single cell's lineage, and $x$ is the fraction of mutant cells as $t \to \infty$ on the event of non-extinction. The atom $\Pr[x = 1] = \delta^z$ is the probability that all $z$ other lineages die out. For $\delta$ near $1$ the mean is much larger than $1/(z+1)$, and for a geometric prior with $v \ll 1$ the two estimates nearly agree, $\hat z_{\mathrm{MAP}} \approx \hat z_{\mathrm{ML}}$.

## Expansion

Of the $z$ non-mutant cells, the number $i$ with surviving lineages is $\mathrm{Binomial}(z, 1-\delta)$. If $i = 0$ the mutant fixes. If $i \ge 1$, the mutant and non-mutant populations are asymptotically $e^{(b-d)t}V$ and $e^{(b-d)t}(V_1+\dots+V_i)$ with i.i.d. exponential $V, V_j$, so $x = V/(V+V_1+\dots+V_i)$ is $\mathrm{Beta}(1,i)$ with $\Pr[x \le \alpha] = 1-(1-\alpha)^i$. Summing over $i$ by the binomial theorem gives $1 - \bigl((1-\delta)(1-\alpha) + \delta\bigr)^z$. Differentiating $z\log(1-\alpha(1-\delta)) + \log z$ in $z$ and setting it to zero gives $\hat z_{\mathrm{ML}}$. Because $\hat z$ grows with $\delta$, a mutation observed at a given frequency arose in a much larger population when cell death is high.

## Sources

- I. Bozic, J. M. Gerold, M. A. Nowak, "Quantifying clonal and subclonal passenger mutations in cancer evolution", PLoS Computational Biology 12 (2016) e1004731, Methods ("Eventual fraction and time of appearance", Eqs (8)–(17)), <https://doi.org/10.1371/journal.pcbi.1004731> (PMC4734774).
