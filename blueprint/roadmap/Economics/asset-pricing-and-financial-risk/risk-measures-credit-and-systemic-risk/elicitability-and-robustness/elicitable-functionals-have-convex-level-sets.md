# Elicitable functionals have convex level sets

Let $\mathcal{P}$ be a convex set of probability measures on a measurable space $(\mathcal{Y}, \mathcal{A})$ and let $T : \mathcal{P} \to \mathbb{R}$ be an [elicitable functional](elicitable-functionals.md).

**Theorem.** For every real $t$, the level set $\{ P \in \mathcal{P} : T(P) = t \}$ is convex: $T(P) = T(Q)$ implies $T(\alpha P + (1 - \alpha) Q) = T(P)$ for all $P, Q \in \mathcal{P}$ and $\alpha \in [0, 1]$.

Indeed, if $S$ is a strictly consistent scoring function and $t^* = T(P) = T(Q)$, then $t^*$ minimizes the expected score under $P$ and under $Q$, hence under the mixture, whose expected score is the corresponding convex combination; strict consistency makes $t^*$ the mixture's value. So a functional whose level sets are not convex cannot be elicited.

## Depends on

- [Elicitable functionals](elicitable-functionals.md): elicitable functionals.

## Proof depends on

- The proof uses only the definitions on this page. The argument is on this page and is the source's proof (Theorem 13 in Appendix B).

## Sources

- I. Steinwart, C. Pasin, R. C. Williamson and S. Zhang, “Elicitation and identification of properties”, *Proceedings of the 27th Conference on Learning Theory*, PMLR 35 (2014), 482–526, <https://proceedings.mlr.press/v35/steinwart14.html>, Theorem 2, with its proof in Appendix B (Theorem 13, after Osband).
- H. Föllmer and S. Weber, “The axiomatic approach to risk measures for capital determination”, *Annual Review of Financial Economics* 7 (2015), 301–337, <https://doi.org/10.1146/annurev-financial-111914-042031>; authors’ copy of 5 January 2015: <https://www.math.hu-berlin.de/~foellmer/papers/FW_2015_01_05.pdf>, Section 8.1 (Lemma 8.3, the same statement attributed to Osband).
- T. Gneiting, “Making and evaluating point forecasts”, *Journal of the American Statistical Association* 106(494) (2011), 746–762, <https://doi.org/10.1198/jasa.2011.r10138>.
