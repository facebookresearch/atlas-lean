# Linear-time adversarial decoding guarantee for quantum expander codes

For a quantum expander code $\mathrm{{HGP}}(H, H)$ built from a two-sided $(\gamma, \delta)$-expander with strong expansion $\delta < 1/6$, the small-set-flip decoder corrects every adversarial $X$- or $Z$-error of weight up to $w_{\max} = c(\gamma, \delta, d_V, d_C)\,\sqrt{n} = \Omega(\sqrt{n})$ in linear time $O(n)$.

Let $G = (V \cup C, E)$ be a $(d_V, d_C)$-biregular two-sided $(\gamma, \delta)$-expander with $|V| = n_0$, $|C| = m_0$, check weights $d_V, d_C \ge 3$, and expansion parameter $\delta < 1/6$. Let $\mathcal{Q} = \mathrm{{HGP}}(H, H)$ be the associated $[[n, k, d]]$ quantum expander code ($n = n_0^2 + m_0^2$), and let $\beta \in (0, 1 - 6\delta)$ be the small-set-flip improvement parameter (a flip subset $F$ inside a generator's support is accepted when it strictly decreases the Hamming weight of the syndrome by at least $\beta d_V |F|$).

(Leverrier–Tillich–Zémor 2015, Lemma 8 and Theorem 9) There exists a positive constant $c = c(\gamma, \delta, \beta, d_V, d_C) > 0$ (scaling as $\Omega(\sqrt{n})$) such that for every adversarial $X$- or $Z$-error $E$ of Hamming weight $|E| \le c\,\sqrt{n}$, the small-set-flip decoder:
- always finds an improving generator-supported flip whenever the remaining reduced error $E'$ is nonzero;
- terminates in at most $O(|E|) \le O(n)$ elementary flips with final residual error lying in the stabilizer group (so decoding succeeds with zero logical error);
- runs in linear time $O(n)$.

## Proof sketch

Because $\delta < 1/6$, every minimal-weight representative $E'$ of the error coset $E + \mathcal{S}$ with $|E'| \le w_{\max}$ has its support concentrated on a set of left/right coordinates of size $\le \gamma \min(n_0, m_0)$, so two-sided expansion forces at least one stabilizer generator $g$ whose restriction $F = E' \cap \operatorname{supp}(g)$ violates strictly more than $(1 - 6\delta)$ of its adjacent checks and therefore decreases the syndrome weight by at least $\beta d_V |F|$ when flipped (Lemma 8). Induction on the strictly decreasing nonnegative integer syndrome weight guarantees that $|E'|$ never crosses the expansion threshold $\gamma \min(n_0, m_0)$ and terminates at syndrome $0$ inside the stabilizer group in $O(|E|)$ steps (Theorem 9).

## Depends on

- [Quantum expander codes from hypergraph products of expander graphs](quantum-expander-codes.md)
- [Small-set-flip decoding algorithm for quantum expander codes](small-set-flip-decoding-algorithm.md)

## Proof depends on

- [Quantum expander codes from hypergraph products of expander graphs](quantum-expander-codes.md)
- [Small-set-flip decoding algorithm for quantum expander codes](small-set-flip-decoding-algorithm.md)

## Sources

- A. Leverrier, J.-P. Tillich and G. Zémor, *Quantum expander codes*, Proc. 56th Annual IEEE FOCS (2015), 810–824, Lemma 8 and Theorem 9. <https://doi.org/10.1109/FOCS.2015.55>
