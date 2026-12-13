# Komlós–Pach–Woeginger almost tight bounds for ε-nets

For fixed VC-dimension d at least 2, the smallest ε-net size guaranteed in every finite range space lies between (d − 2 + 2/(d+2)) and d times (1/ε) ln(1/ε), up to factors 1 + o(1) as ε tends to 0.

**Theorem (Komlós, Pach and Woeginger, 1992).** A *range space* is a pair $(X, \mathcal{R})$ with $\mathcal{R} \subseteq 2^X$. For finite nonempty $X$ and $0 < \varepsilon \le 1$, a set $N \subseteq X$ is an *$\varepsilon$-net* if $N \cap R \ne \emptyset$ for every $R \in \mathcal{R}$ with $|R| \ge \varepsilon |X|$. The *VC-dimension* is the largest size of a set $A \subseteq X$ with $\{A \cap R : R \in \mathcal{R}\} = 2^A$. For an integer $d \ge 1$ and $0 < \varepsilon < 1$ let $f_d(\varepsilon)$ be the least integer $f$ such that every range space $(X, \mathcal{R})$ with $X$ finite and nonempty and VC-dimension at most $d$ has an $\varepsilon$-net with at most $f$ elements. Then for every fixed integer $d \ge 2$, with natural logarithms, as $\varepsilon \to 0^+$,

$$
\Bigl(d - 2 + \frac{2}{d+2} - o(1)\Bigr) \frac{1}{\varepsilon} \ln \frac{1}{\varepsilon} \;\le\; f_d(\varepsilon) \;\le\; \bigl(d + o(1)\bigr) \frac{1}{\varepsilon} \ln \frac{1}{\varepsilon}.
$$

Explicitly: for every $\delta > 0$ there is $\varepsilon_0 = \varepsilon_0(d, \delta) \in (0, 1)$ such that for every $0 < \varepsilon < \varepsilon_0$: (i) every finite nonempty range space of VC-dimension at most $d$ has an $\varepsilon$-net with at most $(d + \delta) \varepsilon^{-1} \ln(1/\varepsilon)$ elements, where $\varepsilon_0$ depends only on $d$ and $\delta$, uniformly over all such range spaces and all sizes of $X$; and (ii) there is a range space $(X_\varepsilon, \mathcal{R}_\varepsilon)$, depending on $\varepsilon$, with $X_\varepsilon$ finite and VC-dimension at most $d$, in which every $\varepsilon$-net has at least $(d - 2 + \frac{2}{d+2} - \delta) \varepsilon^{-1} \ln(1/\varepsilon)$ elements. No single finite $X$ can witness (ii) for all small $\varepsilon$, since $X$ itself is always an $\varepsilon$-net.

If the condition $|R| \ge \varepsilon|X|$ is replaced by $|R| > \varepsilon|X|$, the resulting function $f^{>}_d$ satisfies $f^{>}_d(\varepsilon) \le f_d(\varepsilon) \le f^{>}_d(\varepsilon')$ for all $0 < \varepsilon' < \varepsilon$; since $\varepsilon^{-1}\ln(1/\varepsilon)$ is continuous, both bounds hold verbatim for either convention.

## Expansion

Upper bound (a sharpened Haussler–Welzl double sampling). Let $N$ be $m$ independent uniform draws from $X$ and $T$ a further $\ell$ draws, with $\ell = m \lceil \ln(1/\varepsilon) \rceil$. If a range $R$ with $|R| \ge \varepsilon|X|$ misses $N$, then by a Chernoff bound $R$ contains at least $(1 - \eta)\varepsilon\ell$ points of $T$ with probability at least $1/2$ once $\varepsilon \ell \to \infty$. So it suffices that, with probability below $1/2$, no trace of $\mathcal{R}$ on the $m + \ell$ sampled points contains at least $(1-\eta)\varepsilon\ell$ points of $T$ and none of $N$. Conditioning on the multiset $N \cup T$, a uniformly random split bounds this probability for one trace by $(\ell/(m + \ell))^{(1-\eta)\varepsilon\ell} \le e^{-(1-\eta)\varepsilon m \ell/(m+\ell)}$, and by the Sauer–Shelah lemma there are at most $\sum_{i \le d}\binom{m+\ell}{i} \le (e(m+\ell)/d)^d$ traces. Since $\ln(m + \ell) = (1 + o(1))\ln(1/\varepsilon)$ for $m = \Theta(\varepsilon^{-1}\ln(1/\varepsilon))$, the union bound succeeds with $m = (d + o(1))\varepsilon^{-1}\ln(1/\varepsilon)$, and the support of $N$ is the net.

Lower bound (probabilistic construction). Take a ground set of size $n$ and let $\mathcal{R}$ consist of subsets of a fixed size $r$, each included independently with probability $p$, where $n, r, p$ are chosen as functions of $\varepsilon$. A first-moment count over $(d+1)$-subsets shows that with high probability no $(d+1)$-set is shattered, and a union bound over all candidate sets of size below the target shows that with high probability each of them misses some range of size $r \ge \varepsilon n$; optimizing the parameters yields the constant $d - 2 + \frac{2}{d+2}$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Sauer–Shelah lemma bounding the number of traces on a finite set
- Chernoff bounds for the second sample and the random-split estimate
- First-moment calculations for random set systems with bounded VC-dimension

## Depends on

- [ε-net and ε-sample of a range space](epsilon-net.md)
- [ε-net theorem](epsilon-net-theorem.md)

## Proof depends on

- [ε-net and ε-sample of a range space](epsilon-net.md)
- [ε-net theorem](epsilon-net-theorem.md)
- [Sauer-Shelah bound on traces](../../machine-learning/pac-learning/sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/card-trace-family-le-sum-vc-dim.md)

## Sources

- J. Komlós, J. Pach and G. Woeginger, "Almost tight bounds for ε-nets", *Discrete & Computational Geometry* 7(2) (1992), 163–173, [https://doi.org/10.1007/bf02187833](https://doi.org/10.1007/bf02187833) (main theorems: the upper and lower bounds on the minimum ε-net size for VC-dimension d).
- J. Pach and G. Tardos, "Tight lower bounds for the size of epsilon-nets", *Journal of the American Mathematical Society* 26(3) (2013), 645–658, [https://doi.org/10.1090/s0894-0347-2012-00759-0](https://doi.org/10.1090/s0894-0347-2012-00759-0) (Theorems 1–4 and Lemmas 2.1–2.3; the introduction restates the Komlós–Pach–Woeginger bounds and attributes Theorem A to Matoušek–Seidel–Welzl and Matoušek).
