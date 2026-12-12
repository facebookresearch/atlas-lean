# Adversarially Robust Turnstile Estimation of F_0 and F_2 in Polylogarithmic Space

Does there exist an adversarially robust turnstile streaming algorithm that maintains a $(1\pm\varepsilon)$-approximation of the second moment $F_2$, or of the support size $F_0$, of a frequency vector in $\mathbb{Z}^n$ using space polylogarithmic in $n$ and the stream length?

Fix a universe $[n]=\{1,\dots,n\}$, a constant $c\ge1$, a stream length $m$ with $n\le m\le n^{c}$ and an entry bound $M\le n^{c}$. This is the regime $m=\mathrm{poly}(n)$: then $\log m=\Theta(\log n)$, so space polylogarithmic in $n$ and space polylogarithmic in $m$ are the same requirement, while space polynomial in $m$, such as $m^{1/3}$, is at least $n^{1/3}$. A turnstile stream is a sequence of updates $(i_t,\Delta_t)\in[n]\times\{-1,+1\}$ acting on $x^{(0)}=0$ by $x^{(t)}=x^{(t-1)}+\Delta_t e_{i_t}$, with $|x^{(t)}_i|\le M$ for all $t$ and $i$. Write

$$
F_2(x)=\sum_{i=1}^{n}x_i^2,\qquad F_0(x)=|\{i: x_i\neq 0\}|.
$$

After each update the algorithm outputs a number $y_t$. In the adversarial game an adaptive adversary chooses $(i_t,\Delta_t)$ as a function of $y_1,\dots,y_{t-1}$ (and its own randomness), but not of the algorithm's internal state. For $F\in\{F_0,F_2\}$ the algorithm is $(\varepsilon,\delta)$-robust if, against every adaptive adversary,

$$
\Pr\big[\forall t\le m:\ (1-\varepsilon)F(x^{(t)})\le y_t\le(1+\varepsilon)F(x^{(t)})\big]\ge 1-\delta .
$$

The question: for every fixed $\varepsilon\in(0,1)$ and $\delta=1/3$, is there an $(\varepsilon,\delta)$-robust algorithm for $F_2$ using $(\log n)^{O(1)}$ bits of memory, uniformly over all $m$ in this range? Is there one for $F_0$? Space is counted over the whole run, including any randomness the algorithm stores.

## What would settle it

An $(\varepsilon,1/3)$-robust turnstile algorithm with $(\log n)^{O(1)}$ bits for $F_2$, and one for $F_0$, would answer the question positively for each moment. A space lower bound of $n^{\Omega(1)}$ bits for some fixed $\varepsilon$ against adaptive adversaries, valid for all algorithms and not only linear sketches, would answer it negatively.

## Status

As of 2026-12-12, Ben-Eliezer, Eden and Onak name the existence of efficient adversarially robust turnstile algorithms for moment estimation such as $F_2$ as one of the main open questions of the area in the version cited; this page does not certify its present status. In that version the best robust turnstile bounds are $\tilde O(m^{2/5})$ bits for $F_2$ and $\tilde O(m^{1/3})$ bits for $F_0$, improving the $\tilde O(m^{1/2})$ bound obtained from differential privacy by Hassidim, Kaplan, Mansour, Matias and Stemmer. These bounds are $o(\sqrt{m})$ but polynomial in $m$, hence $n^{\Omega(1)}$ in the regime $n\le m\le n^{c}$; the open question asks for an exponential improvement to $(\log n)^{O(1)}$. These bounds are $o(\sqrt{m})$ but polynomial in $m$, hence $n^{\Omega(1)}$ in the regime $n\le m\le n^{c}$; the open question asks for an exponential improvement to $(\log n)^{O(1)}$. Linear sketches cannot be robust in small dimension (Hardt and Woodruff). A 2026 preprint of Gribelyuk, Lin, Woodruff, Yu and Zhou claims a $(1+\varepsilon)$-approximation of $F_2$ in polylogarithmic space and, for $F_0$ and related symmetric functions, a $2^{O(C)}$-approximation in $\tilde O(n^{1/C})$ times the non-robust space; that claim, if confirmed, would settle the $F_2$ case positively but not the $(1\pm\varepsilon)$ case of $F_0$.

## Depends on

- [Turnstile streams, support size and linear sketches of a frequency vector](../optimal-distinct-elements-and-lp-sampling/turnstile-streams-and-support-size.md)

## Proof depends on

None.

## Sources

- O. Ben-Eliezer, T. Eden and K. Onak, "Adversarially robust streaming via dense–sparse trade-offs", Symposium on Simplicity in Algorithms (SOSA 2022); arXiv:2109.03785v1, [https://arxiv.org/abs/2109.03785v1](https://arxiv.org/abs/2109.03785v1), abstract.
- O. Ben-Eliezer, R. Jayaram, D. P. Woodruff and E. Yogev, "A framework for adversarially robust streaming algorithms", Journal of the ACM 69(2) (2022).
- A. Hassidim, H. Kaplan, Y. Mansour, Y. Matias and U. Stemmer, "Adversarially robust streaming algorithms via differential privacy", NeurIPS 2020.
- M. Hardt and D. P. Woodruff, "How robust are linear sketches to adaptive inputs?", STOC 2013.
- E. Gribelyuk, H. Lin, D. P. Woodruff, H. Yu and S. Zhou, "Adversarial robustness on insertion-deletion streams", preprint, arXiv:2602.20854v2 (2026), [https://arxiv.org/abs/2602.20854v2](https://arxiv.org/abs/2602.20854v2), abstract.
