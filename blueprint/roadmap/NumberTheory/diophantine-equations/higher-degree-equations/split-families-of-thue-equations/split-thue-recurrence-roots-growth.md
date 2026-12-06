# Growth of the roots of a split Thue family

Let $(d, G, \gamma, \delta)$ be a split Thue
recurrence family with $\gamma_1 > 0$. Let $\alpha_i(n)$ ($i, n \in \mathbb{N}$) be reals for which
there is $N$ such that for all $n \ge N$ and $1 \le i \le d$,
$\prod_{k=1}^{d} (\alpha_i(n) - G_k(n)) = 1$
and $|\alpha_i(n) - G_i(n)| < 1/2$. Then there are $c > 0$ and $N'$ such that for all $n \ge N'$
and $1 \le i \le d$ we have $|\alpha_i(n)| \ge c \gamma_i^n$, and for every $1 \le j \le d$ with
$j \ne i$ both $|\alpha_i(n) - \alpha_j(n)|$ and $|\alpha_i(n) - G_j(n)|$ are at least
$c |\delta_d|^n$ if $\{i, j\} = \{d - 1, d\}$, and at least $c \max(\gamma_i, \gamma_j)^n$
otherwise.

## Remarks

**The source's result, not stated by the linked declaration.** Hilgart writes, in Section 2 (p. 5): "Let $\alpha^{(1)} = \alpha^{(1)}(n), \dots, \alpha^{(d)} = \alpha^{(d)}(n)$ be the roots of the polynomial $f_n$. Since $f_n(x) = f_n(x, 1) = (x - G_1(n)) \cdots (x - G_d(n)) - 1$, we expect $\alpha^{(1)}$ to be close to $G_1(n)$, $\alpha^{(2)}$ to be close to $G_2(n)$, and so on." Its Lemma 1 (p. 5) reads:

> The roots $\alpha^{(1)}, \dots, \alpha^{(d)}$ are all real, and for $i = 1, \dots, d$ and
>
> $$\gamma_\epsilon = \gamma_\epsilon(i) = \begin{cases} \gamma_i^{i-1} \cdot \prod_{k=i+1}^{d-2} \gamma_k \cdot \gamma^2 & \text{if } i \notin \{d-1, d\} \\ \gamma^{d-2} \delta_d & \text{otherwise,} \end{cases}$$
>
> we have
>
> $$\alpha^{(i)} = G_i(n) + \frac{1 + O(\gamma_\epsilon^{-n})}{\prod_{k=1, k \neq i}^{d} (G_i(n) - G_k(n))}.$$

Its $\gamma$ is the common dominant root: "We will refer to the dominant roots $\gamma_{d-1}$ and $\gamma_d$ as $\gamma$" (p. 5).

## Expansion

Derived here, not stated in the source: each $G_i$ is a combination, with nonzero coefficients, of the $n$-th powers of distinct roots, among them $\gamma_i \gt 0$, so it is not eventually $0$; as an integer sequence it then does not tend to $0$, so its dominant root satisfies $\gamma_i \ge 1$, and $\gamma \gt \gamma_{d-2} \ge 1$. So $\gamma_\epsilon \ge \gamma^2 \gt 1$ if $i \le d - 2$, and, reading the source's $\delta_d$ as $|\delta_d|$, $\gamma_\epsilon = \gamma^{d-2} |\delta_d| \gt \gamma^{d-3} \gamma_{d-2}^2 \ge 1$ otherwise, by the condition $\gamma_{d-2}^2 \lt \gamma_d |\delta_d|$. The proof of Lemma 1 notes that $\prod_{k \ne i} (G_i(n) - G_k(n)) = \Omega(\gamma_\epsilon^n)$ (p. 6), so by Lemma 1 $\alpha^{(i)}(n) - G_i(n) = O(\gamma_\epsilon^{-n})$, which tends to $0$. For large $n$ the integer centres $G_k(n)$ are distinct, by (2) of the source (p. 5), so they are at least $1$ apart, and the open half-unit intervals around them are disjoint. Each holds exactly one root, $\alpha^{(i)}(n)$: for large $n$ it holds $\alpha^{(i)}(n)$, and the other roots lie in the other intervals. So the statement's $\alpha_i(n)$, a root of $f_n$ within $1/2$ of $G_i(n)$, is $\alpha^{(i)}(n)$ for large $n$, and $\alpha_i(n) - G_i(n) \to 0$.

## Sources

- Tobias Hilgart, *On Split Families of Thue Equations with Linear Recurrence Sequences as Factors*, INTEGERS 25 (2025), Article A35, Lemma 2 (p. 7), including its last sentence (the same bounds with $\alpha^{(j)}$ replaced by $G_j(n)$); Lemma 1 (Section 2, p. 5). $\Omega$ is the paper's lower-bound notation: $|f(n)| \ge c\,g(n)$ for large $n$.
