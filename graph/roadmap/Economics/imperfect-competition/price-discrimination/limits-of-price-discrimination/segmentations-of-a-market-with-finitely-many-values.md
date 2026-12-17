# Segmentations of a monopoly market with finitely many values

A monopolist with zero marginal cost sells a good to a unit mass of consumers, each of whom demands one unit. A
consumer's value for the good is one of $K \ge 1$ numbers $0 < v_1 < \cdots < v_K$. A *market* is a vector
$x = (x_1, \dots, x_K)$ in the simplex

$$X = \Bigl\{x \in \mathbb{R}^K : x_k \ge 0 \text{ for all } k, \ \sum_{k=1}^K x_k = 1\Bigr\},$$

where $x_k$ is the proportion of consumers with value $v_k$; the *support* of $x$ is
$\operatorname{supp}(x) = \{k : x_k > 0\}$. At the price $v_i$ the consumers with values at least $v_i$ buy, and the
*revenue* is

$$R_i(x) = v_i \sum_{j \ge i} x_j .$$

The price $v_k$ is *optimal* for $x$ if $R_k(x) \ge R_i(x)$ for all $i = 1, \dots, K$, and $X_k$ is the set of markets
for which $v_k$ is optimal.

Fix an *aggregate market* $x^* \in X$ and an index $i^*$ with $v_{i^*}$ optimal for $x^*$; write $v^* = v_{i^*}$ for
this *uniform price*. The *maximum feasible surplus*, the *uniform-price producer surplus* and the *uniform-price consumer
surplus* are

$$w^* = \sum_{j=1}^K x_j^* v_j, \qquad \pi^* = R_{i^*}(x^*) = \max_{1 \le i \le K} R_i(x^*), \qquad
u^* = \sum_{j \ge i^*} x_j^* (v_j - v^*).$$

A *segmentation* of $x^*$ is a probability distribution $\sigma$ on $X$ with finite support $\operatorname{supp}(\sigma)$
such that $\sum_{x \in \operatorname{supp}(\sigma)} \sigma(x)\, x = x^*$; the number $\sigma(x)$ is the proportion of
the population in the segment $x$. A *pricing strategy* for $\sigma$ assigns to each $x \in \operatorname{supp}(\sigma)$ a
probability vector $\phi(x) = (\phi_1(x), \dots, \phi_K(x))$, where $\phi_k(x)$ is the probability of charging $v_k$ in
the segment $x$; it is *optimal* if $\phi_k(x) > 0$ implies $x \in X_k$. The *consumer surplus*, *producer surplus* and
*output* of $(\sigma, \phi)$ are

$$U(\sigma, \phi) = \sum_{x \in \operatorname{supp}(\sigma)} \sigma(x) \sum_{k=1}^K \sum_{j \ge k} \phi_k(x)\, x_j (v_j - v_k),
\qquad \Pi(\sigma, \phi) = \sum_{x \in \operatorname{supp}(\sigma)} \sigma(x) \sum_{k=1}^K \phi_k(x)\, R_k(x),$$

$$Q(\sigma, \phi) = \sum_{x \in \operatorname{supp}(\sigma)} \sigma(x) \sum_{k=1}^K \sum_{j \ge k} \phi_k(x)\, x_j .$$

For a nonempty set $S \subseteq \{1, \dots, K\}$ write $\mu(i, S)$ for the least element of $S$ greater than $i$, when
$i \in S$ and $i \ne \max S$. The *extremal market* $x^S$ is

$$x_i^S = \begin{cases} v_{\min S} / v_{\max S}, & i = \max S, \\ v_{\min S}\bigl(1/v_i - 1/v_{\mu(i, S)}\bigr), &
i \in S, \ i \ne \max S, \\ 0, & i \notin S. \end{cases}$$

A segmentation of $x^*$ is *extremal* if every market in its support is $x^S$ for some $S$ containing $i^*$. In a
segment $x$, the *minimum pricing rule* charges $v_{\min \operatorname{supp}(x)}$ with probability one and the
*maximum pricing rule* charges $v_{\max \operatorname{supp}(x)}$ with probability one.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Bergemann, B. Brooks and S. Morris, "The limits of price discrimination", *American Economic Review*
  105(3):921–957, 2015, <https://doi.org/10.1257/aer.20130848>. Read in the published article; section, result and
  equation numbering and page numbers are the article's. Section I (the values, markets, optimal prices and $X_k$, the aggregate market, $v^*$, $w^*$, $\pi^*$ and $u^*$,
  segmentations, pricing rules and their optimality, and the consumer, producer and total surplus, pp. 927–931),
  Section IIA (the extremal markets with (2)–(3) and the formula for $x^S$, p. 932, and extremal and uniform profit
  preserving extremal segmentations, p. 934), Section IIB (the minimum and maximum pricing rules, p. 935) and
  Section IID (output, p. 943). This page fixes one optimal uniform price $v^* = v_{i^*}$. Its *extremal
  segmentation* is the article's uniform profit preserving extremal segmentation, supported on the markets $x^S$
  with $S$ containing $i^*$.
