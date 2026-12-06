# The polynomial-sample question for trace reconstruction

Fix $q,\delta\in(0,1)$. A *trace* of a word $x\in\{0,1\}^n$ is obtained by deleting each bit of $x$ independently with probability $q$ and concatenating the remaining bits. Let $T(n)$ be the least $T$ for which there is a function $f:(\{0,1\}^{\le n})^T\to\{0,1\}^n$ with $\mathbb P[f(\tilde U^1,\dots,\tilde U^T)=x]\ge1-\delta$ for every $x\in\{0,1\}^n$, where $\tilde U^1,\dots,\tilde U^T$ are independent traces of $x$.

The *polynomial-sample question for trace reconstruction* asks whether $T(n)\le n^C$ for some constant $C$ and all large $n$.

## Remarks

**The source's formulation.** Chase: "fix $\delta, q \in (0,1)$. Take $n$ large. For each $x \in \{0,1\}^n$, let $\mu_x$ be the probability distribution on $\{0,1\}^{\le n}$ given by $\mu_x(w) = (1-q)^{|w|}q^{n-|w|}f(w;x)$, where $f(w;x)$ is the number of times $w$ appears as a subsequence in $x$ … The problem is to determine the minimum value of $T = T(n)$ for which there exists a function $f : (\{0,1\}^{\le n})^T \to \{0,1\}^n$ satisfying $\mathbb{P}_{\mu_x^T}[f(\tilde{U}^1, \dots, \tilde{U}^T) = x] \ge 1 - \delta$ for each $x \in \{0,1\}^n$" (Section 1). McGregor, Price and Vorotnikova, with $p$ the deletion probability: "for $p = 1/3$, it is not at all obvious whether the minimal sufficient value $m$ has a polylogarithmic, polynomial, or exponential dependence on $n$" (Section 1). McGregor, Price and Vorotnikova raise the question for $p=1/3$, and Chase poses the problem of determining $T(n)$; the page asks, for each fixed $q$ and $\delta$, whether $T(n)$ is bounded by a polynomial in $n$.

**Known bounds.** Chase: "Fix $q, \delta \in (0,1)$. Then there exists some constant $c = c(q, \delta) > 0$ so that at least $cn^{3/2}/\log^7 n$ traces are required to distinguish between $x_n$ and $y_n$ with probability at least $1 - \delta$" (Theorem 1), for two explicit words $x_n\ne y_n$. In the other direction, Chase shows "that any unknown string $x \in \{0,1\}^n$ can be reconstructed with high probability from $\exp(O(n^{1/5}))$ independently generated traces" (Separating words and trace reconstruction, Abstract, as the publisher prints it).

**Unrefereed claims.** An unrefereed preprint by OpenAI states: "Exact worst-case reconstruction of a binary word from independent deletion traces requires $n^{\Omega(\log\log n)}$ samples for every fixed deletion probability $q\in(0,1)$, even with unrestricted computation and any fixed positive success probability. This gives a negative answer to the polynomial-sample question for binary trace reconstruction." (Abstract). An unrefereed preprint by Burudgunte, Valiant and Wang states: "We show that trace reconstruction on $n$-bit strings is possible using a quasipolynomial number of traces, for any retention probability $p$ that is at least inverse polylogarithmic in $n$." (Abstract).

## Depends on

- [Binary deletion experiment and trace sample budgets](deletion-experiment.md)

## Related topics

- [The one-trace closeness question for trace reconstruction](one-trace-superpolynomial-closeness.md)
- [The superpolynomial-sample question with varying deletion probability](varying-noise-sample-lower-bound.md)

## Sources

- Zachary Chase, "New lower bounds for trace reconstruction", *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 57(2) (2021), 627–643, <https://doi.org/10.1214/20-AIHP1089>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1905.03031v2.
- Zachary Chase, "New lower bounds for trace reconstruction", preprint arXiv:1905.03031v2 (2020), Section 1 and Theorem 1, <https://arxiv.org/abs/1905.03031>.
- Andrew McGregor, Eric Price, Sofya Vorotnikova, "Trace reconstruction revisited", in *Algorithms – ESA 2014*, Lecture Notes in Computer Science 8737 (2014), 689–700, Section 1, <https://doi.org/10.1007/978-3-662-44777-2_57>.
- Zachary Chase, "Separating words and trace reconstruction", in *STOC '21: Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing* (2021), 21–31, Abstract, <https://doi.org/10.1145/3406325.3451118>.
- OpenAI, "Quantitative lower bounds for trace reconstruction", preprint (24 September 2026), Abstract, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf>. The source is an unrefereed preprint.
- Arnav Burudgunte, Paul Valiant, Hongao Wang, "Quasipolynomial trace reconstruction", preprint arXiv:2607.04073 (2026), Abstract, <https://arxiv.org/abs/2607.04073>. The source is an unrefereed preprint.
